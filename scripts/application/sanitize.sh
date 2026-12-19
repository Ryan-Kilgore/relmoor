#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
cd -- "$root"
mode=${1:-}
state=$root/.local/sanitize/$mode-system-tools
build=$root/.local/application/$mode-build/server
if [[ $mode =~ ^(asan|ubsan|tsan|msan)$ && ${RELMOOR_SANITIZER_LOCK:-} != "$mode" ]]; then
    mkdir -p "$state"
    exec flock --close "$state/qualification.lock" env RELMOOR_SANITIZER_LOCK="$mode" "$0" "$mode"
fi
source "$root/scripts/application/clang.sh"
source "$root/scripts/application/clang-sanitizer.sh"

status() {
    printf 'SANITIZER\t%s-%s\t%s\t%s\t%s\n' "$mode" "$1" "$2" "$3" "$4"
}
blocked() {
    printf '%s\n' "$2" >&2
    status transport BLOCKED "$1" "$2"
    status runtime BLOCKED "$1" "$2"
    exit "$1"
}
run() {
    local phase=$1 rc
    shift
    printf 'COMMAND %s-%s:' "$mode" "$phase"
    printf ' %q' "$@"
    printf '\n'
    if "$@"; then
        status "$phase" PASS 0 'completed'
        return 0
    else
        rc=$?
        status "$phase" FAIL "$rc" "exit $rc; see sanitizer diagnostics"
        return "$rc"
    fi
}

allocator_msan() {
    local binary diagnostics rc
    binary=$state/harness-memory-test
    diagnostics=$state/uninitialized-read.log
    mkdir -p -- "$state"
    "$CXX" -std=c++23 $sanitizer_compile -fPIE -pie \
        -ffunction-sections -fdata-sections -Wl,--gc-sections \
        -DNDEBUG -DRELMOOR_PROVIDER_TEST_FIXTURE=1 -Iextension/src \
        extension/src/pg/memory/arena.cpp application/tests/pg_memory_msan.cpp -o "$binary" || return "$?"
    export MSAN_OPTIONS="halt_on_error=1:exit_code=86:external_symbolizer_path=$symbolizer"
    "$binary" || return "$?"
    rc=0
    "$binary" --uninitialized-read > "$diagnostics" 2>&1 || rc=$?
    if [[ $rc != 86 ]] || ! grep -q 'MemorySanitizer: use-of-uninitialized-value' "$diagnostics"; then
        cat -- "$diagnostics"
        printf 'Expected an MSan failure on the deliberately unwritten buddy block (exit %s)\n' "$rc" >&2
        return 1
    fi
    printf '%s\n' 'PASS: MSan rejects reading an unwritten buddy block'
}

if [[ ! $mode =~ ^(asan|ubsan|tsan|msan)$ ]]; then
    echo 'usage: sanitize.sh asan|ubsan|tsan|msan' >&2
    exit 2
fi
harness_select_clang || blocked 78 'Clang drivers unavailable'
harness_sanitizer_flags "$mode" || blocked 78 'Clang sanitizer runtime unavailable'
symbolizer=$(harness_symbolizer) || blocked 78 'llvm-symbolizer unavailable'
case "$mode" in
    msan)
        run allocator allocator_msan
        exit
        ;;
    asan)
        export ASAN_OPTIONS=detect_leaks=0:halt_on_error=1:abort_on_error=1
        export ASAN_SYMBOLIZER_PATH=$symbolizer
        ;;
    tsan)
        export TSAN_OPTIONS="halt_on_error=1:exitcode=66:external_symbolizer_path=$symbolizer"
        ;;
esac
export UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1:external_symbolizer_path=$symbolizer"
pg=$state/postgresql-19.0/bin
JOBS=${RELMOOR_BUILD_JOBS:-4} extension/tools/sanitize.sh "$mode" ||
    blocked 78 'Instrumented PostgreSQL did not build'
native_log=$state/application-native.log
if ! env RELMOOR_NATIVE_SELECT=0 RELMOOR_NATIVE_TRANSPORT_CFLAGS="$sanitizer_compile" \
    RELMOOR_NATIVE_TRANSPORT_LINK="$sanitizer_link" \
    scripts/application/setup-native.sh > "$native_log" 2>&1; then
    tail -70 "$native_log"
    blocked 78 'Instrumented private QUIC and reactor dependencies did not build'
fi
native=$(awk '/^RELMOOR_NATIVE_DIR=/ {sub(/^RELMOOR_NATIVE_DIR=/, ""); print; exit}' "$native_log")
[[ -r $native/lib/liburing.a && -r $native/lib/libngtcp2.a ]] || blocked 78 'Instrumented native kit path unavailable'
printf 'Instrumented private transport: %s\n' "$native"
harness_cmake "$root" "$build" -DPG_CONFIG="$pg/pg_config" -DCMAKE_BUILD_TYPE=Debug \
    -DRELMOOR_NATIVE_DIR="$native" \
    -DRELMOOR_APPLICATION=ON -DRELMOOR_PROVIDER_TEST_FIXTURE=ON -DRELMOOR_BENCH_STAGE_PROFILE=OFF \
    -DCMAKE_C_FLAGS="$sanitizer_compile" -DCMAKE_C_FLAGS_DEBUG= \
    -DCMAKE_CXX_FLAGS="$sanitizer_compile" -DCMAKE_CXX_FLAGS_DEBUG= \
    -DCMAKE_EXE_LINKER_FLAGS="$sanitizer_link" -DCMAKE_MODULE_LINKER_FLAGS="$sanitizer_link" ||
    blocked "$?" 'Sanitizer configure failed'
cmake --build "$build" --parallel "${RELMOOR_BUILD_JOBS:-4}" \
    --target qualification ||
    blocked "$?" 'Sanitizer build failed'

standalone() (
    if [[ $mode == asan ]]; then
        export ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:abort_on_error=1
    fi
    python3 -I -B application/tests/server_v2_suite.py --build "$build" native || return "$?"
    "$build/harness-reactor-test" || return "$?"
    "$build/harness-provider-test" || return "$?"
)

transport=0 runtime=0
run transport standalone || transport=$?
runtime_cuts() {
    export HARNESS_PG_BIN=$pg
    if [[ $mode == asan ]]; then
        # The failed-recheck fixture preloads its interposer into postgres.
        # Keep ASan ahead of that interposer in the loader's initial list.
        export RELMOOR_IPC_SANITIZER_PRELOAD=$sanitizer_runtime
    fi
    local rc=0
    for case in live runner persistence ipc buffered pressure recovery; do
        python3 -I -B application/tests/server_v2_suite.py --build "$build" "$case" || rc=$?
    done
    return "$rc"
}
run runtime runtime_cuts || runtime=$?
if (( transport )); then exit "$transport"; fi
exit "$runtime"
