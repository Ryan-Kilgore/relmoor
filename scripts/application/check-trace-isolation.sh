#!/usr/bin/env bash
set -euo pipefail
timing=$1 traced=$2
symbols=$(mktemp)
trap 'rm -f -- "$symbols"' EXIT
ordinary() {
    nm -C --defined-only "$1/harness.so" > "$symbols"
    if grep -E 'harness::fixture_stage::|__wrap_harness_(session_command|tool_ingest)' "$symbols"; then
        echo "Unexpected recorder in $1/harness.so" >&2
        return 1
    fi
}
ordinary "$timing"
nm -C --defined-only "$traced/harness.so" > "$symbols"
for name in __wrap_harness_session_command __wrap_harness_tool_ingest 'harness::fixture_stage::record('; do
    grep -F "$name" "$symbols"
done
# Exercise the ordinary build entry point on a previously instrumented CMake cache.
RELMOOR_BUILD_DIR="$traced" scripts/application/build.sh fixture harness
ordinary "$traced"
RELMOOR_BUILD_DIR="$traced" RELMOOR_BENCH_STAGE_PROFILE=ON scripts/application/bench-build.sh harness
echo 'PASS: timing and reconfigured ordinary packages are free of wrapper and recorder symbols'
