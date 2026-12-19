#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
cd "$root"
state=$root/.local/application
timing=${RELMOOR_BUILD_DIR:-$state/bench-build}
traced=$state/bench-traced
results=$state/bench-runs
mkdir -p "$results"
mode=${1:-quick}
case $mode in
    quick|full|profile|tools|plans|check) shift || true ;;
    -*) mode=quick ;;  # Existing script callers can still pass orchestrator options directly.
    *) echo 'usage: just bench [quick|full|profile|tools|plans|check] [arguments...]' >&2; exit 2 ;;
esac
if [[ $(realpath -m "$timing") == "$(realpath -m "$traced")" ]]; then
    echo 'Timing and trace builds require distinct directories' >&2
    exit 2
fi
if [[ ${RELMOOR_BENCH_LOCKED:-0} != 1 ]]; then
    # Hold the selected products while a cluster may install or reinstall them.
    # In particular, trace-isolation reconfigures its traced package in place.
    mkdir -p "$timing"
    locks=(flock --close "$timing/.benchmark.lock")
    if [[ $mode == tools || $mode == check ]]; then
        mkdir -p "$traced"
        locks+=(flock --close "$traced/.benchmark.lock")
    fi
    exec "${locks[@]}" env RELMOOR_BENCH_LOCKED=1 "$0" "$mode" "$@"
fi
build_timing() { RELMOOR_BUILD_DIR="$timing" RELMOOR_BENCH_STAGE_PROFILE=OFF scripts/application/bench-build.sh "$@"; }
build_traced() {
    RELMOOR_BUILD_DIR="$traced" RELMOOR_BENCH_STAGE_PROFILE=ON scripts/application/bench-build.sh harness
}
measure() {
    "${PYTHON:-python3}" -B application/benchmarks/bench_orchestrator.py --build "$timing" --output-dir "$results" "$@"
}
tools() { measure --tool-baseline --tool-profile-build "$traced" "$@"; }

if [[ $mode == profile && ${1:-} == tools ]]; then
    shift
    build_timing benchmark
    run_dir=$(mktemp -d "$results/tool-profile.XXXXXXXX")
    echo "Signed tool profile: $run_dir"
    scripts/application/profile-tools.sh "$timing" "$run_dir" "$@"
    exit
fi

case $mode in
    quick|full|profile)
        build_timing
        measure --mode "$mode" "$@"
        ;;
    tools)
        build_timing
        build_traced
        tools "$@"
        ;;
    plans)
        build_timing harness fixture-provider bench-tool
        if (( $# )); then
            output=$1
            shift
        else
            output=$(mktemp -d "$results/plans.XXXXXXXX")/plans.json
        fi
        printf 'Plan result: %s\n' "$output"
        python3 -I -B application/benchmarks/bench_retained_plans.py "$timing" "$output" "$@"
        ;;
    check)
        run_dir=$(mktemp -d "$results/check.XXXXXXXX")
        printf 'Benchmark qualification logs: %s\n' "$run_dir"
        source scripts/application/gate-results.sh
        dependent benchmark-package '' scripts/application/check-build-matrix.sh benchmark
        dependent stage-shared-atomics '' python3 -B application/benchmarks/stage_atomic.py
        dependent benchmark-statistics '' python3 -B application/benchmarks/bench_stats_test.py
        dependent build-timing '' build_timing benchmark bench-stage-forwarding bench-mixed-probe-test
        dependent mixed-probe-accounting build-timing "$timing/bench-mixed-probe-test"
        dependent trace-forwarding build-timing "$timing/bench-stage-forwarding"
        dependent build-traced '' build_traced
        dependent tool-correlation 'build-timing build-traced' tools --tool-epoch-seconds 1 "$@"
        dependent trace-isolation 'build-timing build-traced' scripts/application/check-trace-isolation.sh "$timing" "$traced"
        printf 'Benchmark qualification table: %s/gates.tsv\n' "$run_dir"
        exit "$result"
        ;;
esac
