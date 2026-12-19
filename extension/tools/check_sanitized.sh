#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || ( $1 != asan && $1 != tsan ) ]]; then
    printf 'usage: %s {asan|tsan}\n' "$0" >&2
    exit 2
fi
mode=$1
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd -- "$root"
state="$root/.local/sanitize/$mode-system-tools"
logs=$(mktemp -d "$state/check.XXXXXXXX")
source "$root/scripts/application/clang.sh"
source "$root/scripts/application/clang-sanitizer.sh"
harness_select_clang
symbolizer=$(harness_symbolizer)
echo "Sanitizer reports and fixtures: $logs"

# Require the expected runtime, and both server and module instrumentation.
for binary in "$state/postgresql-19.0/bin/postgres" "$state/build/harness.so"; do
    readelf -d "$binary" > "$logs/${binary##*/}.dynamic"
    readelf -Ws "$binary" > "$logs/${binary##*/}.symbols"
    if [[ $mode == asan ]]; then
        grep -Eq 'NEEDED.*libclang_rt\.asan(-x86_64)?\.so' "$logs/${binary##*/}.dynamic"
        grep -q ' UND __asan_' "$logs/${binary##*/}.symbols"
        grep -q ' UND __ubsan_' "$logs/${binary##*/}.symbols"
    else
        grep -Eq 'NEEDED.*libclang_rt\.tsan(-x86_64)?\.so' "$logs/${binary##*/}.dynamic"
        grep -q ' UND __tsan_' "$logs/${binary##*/}.symbols"
    fi
    sha256sum -- "$binary"
done
sha256sum -- "$state/build/harness--1.0.sql"

if [[ $mode == asan ]]; then
    export ASAN_OPTIONS="detect_leaks=0:halt_on_error=1:abort_on_error=1:log_path=$logs/diagnostic"
    export ASAN_SYMBOLIZER_PATH="$symbolizer"
    export UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1:external_symbolizer_path=$symbolizer:log_path=$logs/diagnostic"
else
    export TSAN_OPTIONS="halt_on_error=1:exitcode=66:external_symbolizer_path=$symbolizer:log_path=$logs/diagnostic"
fi
args=(--pg-config "$state/pg_config" --build-dir "$state/build" --keep)
failed=0
for case in integration stress fuzz review contract; do
    case "$case" in
        review) runner=(extension/tools/check_hardening.py) ;;
        contract) runner=(extension/tools/contract_cuts.py) ;;
        *) runner=(tests/run.py "$case") ;;
    esac
    if ! python3 -I -B "${runner[@]}" "${args[@]}" 2>&1 | tee "$logs/$case.out"; then
        failed=1
    fi
    fixture=$(awk '/^fixture retained: / { print $3 }' "$logs/$case.out")
    if [[ -n $fixture && -f $fixture/postgres.log ]]; then
        cp -- "$fixture/postgres.log" "$logs/$case.postgres.log"
    else
        failed=1
    fi
    (( failed == 0 )) || break
done

shopt -s nullglob
reports=("$logs"/diagnostic.*)
if (( ${#reports[@]} )); then
    cat -- "${reports[@]}" >&2
    failed=1
fi
if grep -HE 'AddressSanitizer|UndefinedBehaviorSanitizer|ThreadSanitizer|runtime error:|SUMMARY: .*Sanitizer' "$logs"/*.out "$logs"/*.postgres.log >&2; then
    failed=1
fi
if (( failed )); then
    echo "FAIL $mode verification; see $logs" >&2
    exit 1
fi
printf 'PASS %s loaded-server integration, stress, fuzz, review and contract cuts; no sanitizer reports\n' "$mode"
