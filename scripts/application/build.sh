#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
source "$root/scripts/application/clang.sh"
harness_select_clang
state=$root/.local/application
kind=${1:-production}
if (( $# )); then shift; fi
case "$kind" in
    production) variant=build; fixture=OFF ;;
    fixture) variant=test-build; fixture=ON ;;
    *) echo 'usage: build.sh [production|fixture]' >&2; exit 2 ;;
esac
pg=${HARNESS_PG_BIN:-$root/.local/postgres/postgresql-19.0/bin}/pg_config
if [[ ! ${HARNESS_PG_BIN+x} ]]; then
    "$root/scripts/application/setup-postgres-networking.sh" --stock
fi
if [[ ! -x $pg ]]; then
    printf 'PostgreSQL 19 pg_config not found: %s\n' "$pg" >&2
    exit 1
fi
"$root/scripts/application/setup-native.sh"
native=${RELMOOR_NATIVE_DIR:-$(realpath -e -- "$state/native/current")}
build=${RELMOOR_BUILD_DIR:-$state/$variant}
harness_cmake "$root" "$build" -DPG_CONFIG="$pg" \
    -DRELMOOR_NATIVE_DIR="$native" -DRELMOOR_APPLICATION=ON -DRELMOOR_PROVIDER_TEST_FIXTURE="$fixture" -DRELMOOR_BENCH_STAGE_PROFILE=OFF
targets=(--target product)
if [[ $kind == fixture ]]; then targets=(--target qualification); fi
if (( $# )); then targets=(--target "$@"); fi
cmake --build "$build" "${targets[@]}" --parallel "${RELMOOR_BUILD_JOBS:-4}"
