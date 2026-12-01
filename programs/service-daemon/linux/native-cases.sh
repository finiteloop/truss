#!/bin/sh
set -eu

check_retained() {
    cmp expected "$destination"
    [ "$(find output -maxdepth 1 -type f | wc -l)" -eq 1 ]
}

check_log() {
    [ ! -s stdout ]
    printf '{"level":"%s","msg":"service-daemon finished","fields":[["exit_status",%s]]}\n' \
        "$1" "$2" > expected-log
    cmp expected-log stderr
}

children() {
    if [ "$(uname -s)" = Linux ]; then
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

interrupt_supervisor() (
    signal=$1
    supervisor=
    child=
    attempt=0
    while [ "$attempt" -lt 100 ]; do
        if [ -s supervisor ]; then
            supervisor=$(cat supervisor)
            child=$(children "$supervisor")
        fi
        [ -z "$child" ] || break
        attempt=$((attempt + 1))
        sleep 0.02
    done
    if [ -z "$child" ]; then
        if [ -n "$supervisor" ]; then kill -KILL "$supervisor" 2>/dev/null || :; fi
        printf '%s worker never appeared for SIG%s\n' "$stage" "$signal" >&2
        exit 1
    fi
    printf '%s\n' "$child" > worker
    kill "-$signal" "$supervisor"
)

check_cancelled() {
    signal=$1
    rm -f supervisor worker
    mkfifo "input-$signal"
    exec 3<> "input-$signal"
    printf 'incomplete replacement\n' >&3
    interrupt_supervisor "$signal" &
    sender=$!
    status=0
    # Keep the daemon in the foreground so the shell leaves SIGINT enabled.
    sh -c 'printf "%s\n" "$$" > supervisor; exec "$@"' sh "$daemon" "$PWD/output" result \
        <&3 >stdout 2>stderr || status=$?
    wait "$sender"
    exec 3>&-
    [ "$status" -eq 4 ]
    check_log warn 4
    set -- $(cat worker)
    [ "$#" -eq 1 ]
    if kill -0 "$1" 2>/dev/null; then
        printf '%s worker survived SIG%s cancellation\n' "$stage" "$signal" >&2
        return 1
    fi
    check_retained
}

run_stage() (
    stage=$1
    daemon=$2
    mkdir "$stage"
    cd "$stage"
    mkdir output
    destination="$PWD/output/result"
    printf 'previous\n' > "$destination"
    { printf 'binary start\000\001'; head -c 131075 /dev/zero; printf '\000\002binary end\n'; } > expected
    "$daemon" "$PWD/output" result < expected >stdout 2>stderr
    check_retained
    check_log info 0

    # A closed input descriptor makes the worker fail independently of the
    # supervisor's pipe. Keep the successfully published output.
    status=0
    if [ "${TRUSS_DAEMON_TRANSLATED:-no}" = yes ]; then
        # The translator can supply a readable descriptor when fd 0 is closed.
        "$daemon" "$PWD/output" result 0>unreadable-input >stdout 2>stderr || status=$?
    else
        "$daemon" "$PWD/output" result <&- >stdout 2>stderr || status=$?
    fi
    [ "$status" -eq 1 ]
    check_retained
    check_log error 1

    check_cancelled INT
    check_cancelled TERM

    printf 'replacement with read-only stderr\n' > expected
    "$daemon" "$PWD/output" result < expected >stdout 2< expected
    [ ! -s stdout ]
    check_retained
    printf '%s passed binary transfer, failed worker, SIGINT, SIGTERM, reap and structured stderr\n' "$stage"
)

run_stage c0 "$1"
run_stage c2 "$2"
