#!/bin/sh
set -eu

platform=$(uname -s)

children() {
    if [ "$platform" = Linux ]; then
        if [ -r "/proc/$1/task/$1/children" ]; then
            cat "/proc/$1/task/$1/children" 2>/dev/null || :
        else
            # Some Linux hosts expose parent PIDs without the task children file.
            cat /proc/[0-9]*/status 2>/dev/null |
                awk -v parent="$1" '
                    /^Pid:/ { pid = $2 }
                    /^PPid:/ && $2 == parent { print pid }
                '
        fi
    else
        pgrep -P "$1" || :
    fi
}

child_name() {
    if [ "$platform" = Linux ]; then
        cat "/proc/$1/comm" 2>/dev/null || :
    else
        ps -p "$1" -o comm= 2>/dev/null || :
    fi
}

check_retained() {
    cmp expected "$destination"
    [ "$(find output -maxdepth 1 -type f | wc -l)" -eq 1 ]
    [ -z "$(find output -maxdepth 1 -name '.truss-replace-*' -print)" ]
}

check_status() {
    status=$1
    level=$2
    [ ! -s stdout ]
    printf '{"level":"%s","msg":"service-daemon finished","fields":[["exit_status",%s]]}\n' \
        "$level" "$status" > expected-log
    cmp expected-log stderr
    check_retained
}

cancel_when_fed() (
    signal=$1
    supervisor=
    attempt=0
    while [ "$attempt" -lt 100 ]; do
        if [ -s supervisor ]; then
            supervisor=$(cat supervisor)
            set -- $(children "$supervisor")
            if [ "$#" -eq 2 ]; then
                for executable in "$@"; do
                    name=$(child_name "$executable")
                    case "$name" in
                        cat|*/cat)
                            printf '%s\n' "$@" > workers
                            kill "-$signal" "$supervisor"
                            exit 0
                            ;;
                    esac
                done
            fi
        fi
        attempt=$((attempt + 1))
        sleep 0.02
    done
    if [ -n "$supervisor" ]; then kill -KILL "$supervisor" 2>/dev/null || :; fi
    printf '%s direct exec worker and feeder did not appear for SIG%s\n' "$stage" "$signal" >&2
    exit 1
)

check_cancelled() {
    signal=$1
    rm -f supervisor workers
    mkfifo "input-$signal"
    exec 3<> "input-$signal"
    printf 'unpublished partial input\000\001' >&3
    cancel_when_fed "$signal" &
    sender=$!
    status=0
    # Keep the daemon in the foreground so the shell leaves SIGINT enabled.
    sh -c 'printf "%s\n" "$$" > supervisor; exec "$@"' sh "$daemon" "$PWD/output" result /bin/cat \
        <&3 3>&- >stdout 2>stderr || status=$?
    wait "$sender"
    exec 3>&-
    [ "$status" -eq 4 ]
    set -- $(cat workers)
    [ "$#" -eq 2 ]
    for pid in "$@"; do
        if kill -0 "$pid" 2>/dev/null; then
            printf '%s child %s survived SIG%s cancellation\n' "$stage" "$pid" "$signal" >&2
            exit 1
        fi
    done
    check_status 4 warn
}

failed_run() {
    wanted=$1
    shift
    status=0
    "$daemon" "$PWD/output" result "$@" < input >stdout 2>stderr || status=$?
    [ "$status" -eq "$wanted" ]
    check_status "$wanted" error
}

run_stage() (
    stage=$1
    daemon=$2
    mkdir "$stage"
    cd "$stage"
    mkdir output
    destination="$PWD/output/result"
    printf 'previous\n' > "$destination"
    { printf 'binary start\000\001'; head -c 131075 /dev/zero; printf '\000\002binary end\n'; } > input
    cp input expected
    TRUSS_DAEMON_TEST_PARENT=outside "$daemon" "$PWD/output" result /bin/sh -c '
        [ "$#" -eq 2 ] && [ "$1" = "two words" ] && [ -z "$2" ] &&
        [ "${TRUSS_DAEMON_TEST_PARENT+x}" != x ] && exec /bin/cat
    ' relay 'two words' '' < input >stdout 2>stderr
    check_status 0 info

    failed_run 1 /truss-fixture-absent/exec
    failed_run 1 /bin/sh -c 'printf "%s\n" "$$" > failed-worker; printf "unpublished child output\n"; exit 127'
    [ -s failed-worker ]

    if kill -0 "$(cat failed-worker)" 2>/dev/null; then
        printf '%s failed exec child survived exit 127\n' "$stage" >&2
        exit 1
    fi
    failed_run 2 relative-command

    head -c 1048576 /dev/zero > input
    cp input expected
    "$daemon" "$PWD/output" result /bin/cat < input >stdout 2>stderr
    check_status 0 info
    head -c 1048580 /dev/zero > input
    failed_run 3 /bin/cat

    check_cancelled INT
    check_cancelled TERM
    printf '%s passed exec relay, launch/exit failure, limit, SIGINT, SIGTERM, exact reap, and preservation\n' "$stage"
)

run_stage c0 "$1"
run_stage c2 "$2"
