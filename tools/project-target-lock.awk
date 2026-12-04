# Extract the exact target bytes used by checkout native-bundle fixtures.
function invalid() {
    failed = 1
    exit 1
}

NR == 1 {
    if ($0 == "truss-bootstrap-lock-set-v1")
        package_set = 1
    else if ($0 == "truss-linux-native-lock-set-v1")
        native_set = 1
    else {
        legacy = ($0 == "truss-bootstrap-lock-v1")
        if (legacy)
            found = (target == "aarch64-apple-darwin")
        print
    }
    next
}

package_set {
    if (NR == 2) {
        if ($1 != "targets")
            invalid()
        for (i = 2; i <= NF; i++) {
            if ($i in targets)
                invalid()
            targets[$i] = 2 ^ (i - 2)
        }
        if (!(target in targets))
            invalid()
        bit = targets[target]
        maximum = 2 ^ (NF - 1)
        print "truss-bootstrap-lock-v2"
        print "target " target
        found = 1
    } else {
        if ($1 !~ /^[1-9][0-9]*$/ || $1 >= maximum || NF < 2)
            invalid()
        if (int($1 / bit) % 2)
            print substr($0, index($0, " ") + 1)
    }
    next
}

native_set {
    if (!in_section) {
        if ($1 != "begin" || NF != 2 || $2 in targets)
            invalid()
        targets[$2] = 1
        selected = ($2 == target)
        in_section = 1
    } else if ($0 == "end") {
        if (selected)
            found = 1
        in_section = 0
    } else if (selected)
        print
    next
}

{
    if (NR == 2 && !legacy)
        found = ($0 == "target " target)
    print
}

END {
    if (failed || !found || in_section)
        exit 1
}
