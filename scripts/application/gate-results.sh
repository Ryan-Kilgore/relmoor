# Sourced by the server and benchmark drivers after creating a private run_dir.
header=$'gate\tstatus\texit\tlog\treason'
printf '%s\n' "$header" > "$run_dir/gates.tsv"
printf '%s\n' "$header"
declare -A status
result=0

record() {
    local id=$1 outcome=$2 rc=$3 log=$4 reason=$5 required=${6:-yes}
    status[$id]=$outcome
    printf '%s\t%s\t%s\t%s\t%s\n' "$id" "$outcome" "$rc" "$log" "$reason" >> "$run_dir/gates.tsv"
    printf '%s\t%s\t%s\t%s\t%s\n' "$id" "$outcome" "$rc" "$log" "$reason"
    if [[ $required == yes && $outcome != PASS ]] && (( result == 0 )); then
        if [[ $rc == - || $rc == 0 ]]; then result=1; else result=$rc; fi
    fi
}

capture() {
    local id=$1
    shift
    log=$id.log
    {
        printf '$'
        printf ' %q' "$@"
        printf '\n'
    } > "$run_dir/$log"
    rc=0
    if "$@" >> "$run_dir/$log" 2>&1; then :; else rc=$?; fi
}

dependent() {
    local id=$1 dependencies=$2 dep
    shift 2
    for dep in $dependencies; do
        if [[ ${status[$dep]} != PASS ]]; then
            record "$id" BLOCKED - - "requires $dep (${status[$dep]})"
            return
        fi
    done
    local log rc marker reason
    capture "$id" "$@"
    if (( rc == 0 )); then
        record "$id" PASS "$rc" "$log" completed
    else
        marker=$(awk '/^BLOCKED: / { sub(/^BLOCKED: /, ""); line=$0 } END { print line }' "$run_dir/$log")
        if [[ -n $marker || $rc == 78 || $rc == 126 || $rc == 127 ]] ||
            [[ $id == build-* ]] ||
            grep -Eq 'toolchain is not ready|missing or unusable Lean|missing Mathlib object|PostgreSQL 19 is not provisioned|ModuleNotFoundError:|command not found' "$run_dir/$log"; then
            record "$id" BLOCKED "$rc" "$log" "${marker:-setup or dependency failed (exit $rc)}"
        else
            reason="exit $rc; see gate log"
            if (( rc == 124 )); then reason='timeout (exit 124)'; fi
            if (( rc > 128 )); then reason="signal $((rc - 128)) (exit $rc)"; fi
            record "$id" FAIL "$rc" "$log" "$reason"
        fi
    fi
}
