#!/usr/bin/env bash
# Explicit opt-in benchmark build; never invoked by normal test targets.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
source "$root/scripts/application/clang.sh"
harness_select_clang
build=${RELMOOR_BUILD_DIR:-$root/.local/application/bench-build}
pg=${HARNESS_PG_BIN:-$root/.local/postgres/postgresql-19.0/bin}/pg_config
if [[ ! ${HARNESS_PG_BIN+x} ]]; then
    "$root/scripts/application/setup-postgres-networking.sh" --stock
fi
if [[ ! ${RELMOOR_NATIVE_DIR+x} ]]; then
    "$root/scripts/application/setup-native.sh"
fi
native=${RELMOOR_NATIVE_DIR:-$(realpath -e -- "$root/.local/application/native/current")}
if [[ ! -x $pg || ! -f $native/lib/libprotobuf-lite.a ]]; then
    echo 'Provision the pinned PostgreSQL and native application dependencies first.' >&2
    exit 1
fi
mkdir -p -- "$build"
# A source archive can sit inside an unrelated checkout.
source_commit=unknown
if [[ $(git -C "$root" rev-parse --show-toplevel 2>/dev/null) == "$root" ]]; then
    source_commit=$(git -C "$root" rev-parse --verify HEAD 2>/dev/null) || source_commit=unknown
fi
printf '%s\n' "$source_commit" > "$build/source-commit.txt"
harness_cmake "$root" "$build" -DPG_CONFIG="$pg" \
    -DRELMOOR_NATIVE_DIR="$native" -DRELMOOR_APPLICATION=ON -DRELMOOR_PROVIDER_TEST_FIXTURE=ON \
    -DRELMOOR_BENCH_STAGE_PROFILE="${RELMOOR_BENCH_STAGE_PROFILE:-OFF}" \
    -DCMAKE_BUILD_TYPE=RelWithDebInfo \
    '-DCMAKE_C_FLAGS_RELWITHDEBINFO=-O2 -g -fno-omit-frame-pointer -DNDEBUG' \
    '-DCMAKE_CXX_FLAGS_RELWITHDEBINFO=-O2 -g -fno-omit-frame-pointer -DNDEBUG'
if (( $# == 0 )); then set -- benchmark; fi
cmake --build "$build" --parallel "${RELMOOR_BUILD_JOBS:-4}" \
    --target "$@"
