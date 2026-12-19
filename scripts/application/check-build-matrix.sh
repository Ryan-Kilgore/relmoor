#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
source "$root/scripts/application/clang.sh"
harness_select_clang
cd -- "$root"
kit=${HARNESS_PG_BIN:-"$root/.local/postgres/postgresql-19.0/bin"}
if [[ ! ${HARNESS_PG_BIN+x} ]]; then
    "$root/scripts/application/setup-postgres-networking.sh" --stock
fi
mkdir -p "$root/.local/application"
matrix=$(mktemp -d "$root/.local/application/qualification-builds.XXXXXX")
trap 'rm -rf -- "$matrix"' EXIT
case ${1:-server} in
  server) modes=(production fixture sdk-only extension-only substrate) ;;
  benchmark) modes=(benchmark) ;;
  *) echo 'usage: check-build-matrix.sh [server|benchmark]' >&2; exit 2 ;;
esac
if [[ ${modes[0]} != benchmark ]]; then
  if [[ ! ${RELMOOR_NATIVE_DIR+x} ]]; then
    scripts/application/setup-native.sh
  fi
  native=${RELMOOR_NATIVE_DIR:-$(realpath -e -- "$root/.local/application/native/current")}
fi
if [[ ${modes[0]} == benchmark ]]; then
  if cmake -S . -B "$matrix/invalid" -DRELMOOR_BENCH_STAGE_PROFILE=ON -DRELMOOR_PROVIDER_TEST_FIXTURE=OFF >"$matrix/negative.log" 2>&1; then
    echo "Stage tracing unexpectedly configured without fixture support" >&2
    exit 1
  fi
  rg -F "Benchmark stage tracing requires RELMOOR_PROVIDER_TEST_FIXTURE" "$matrix/negative.log"
  if cmake -S . -B "$matrix/no-sdk" -DRELMOOR_BENCH_STAGE_PROFILE=ON -DRELMOOR_PROVIDER_TEST_FIXTURE=ON -DRELMOOR_BUILD_SDK=OFF >"$matrix/no-sdk.log" 2>&1; then
    echo "Stage tracing unexpectedly configured without the benchmark targets" >&2
    exit 1
  fi
  rg -F "Benchmark stage tracing requires the application extension and SDK" "$matrix/no-sdk.log"
fi
for mode in "${modes[@]}"; do
  build=$matrix/$mode
  opts=()
  version=0.0.1
  case "$mode" in
    fixture) opts+=(-DRELMOOR_PROVIDER_TEST_FIXTURE=ON);;
    sdk-only) opts+=(-DRELMOOR_BUILD_EXTENSION=OFF -DRELMOOR_PROVIDER_TEST_FIXTURE=ON);;
    extension-only) opts+=(-DRELMOOR_BUILD_SDK=OFF -DRELMOOR_PROVIDER_TEST_FIXTURE=ON);;
    substrate) version=1.0; opts+=(-DRELMOOR_APPLICATION=OFF -DRELMOOR_BUILD_SDK=OFF);;
  esac
  if [[ $mode == benchmark ]]; then
    RELMOOR_BUILD_DIR="$build" scripts/application/bench-build.sh
  else
    if [[ $mode != sdk-only ]]; then opts+=(-DPG_CONFIG="$kit/pg_config"); fi
    if [[ $mode != substrate ]]; then opts+=(-DRELMOOR_NATIVE_DIR="$native"); fi
    harness_cmake . "$build" "${opts[@]}"
    target=product
    if [[ $mode == fixture || $mode == sdk-only || $mode == extension-only ]]; then target=qualification; fi
    cmake --build "$build" --target "$target" --parallel "${RELMOOR_BUILD_JOBS:-5}"
    measurement=$(find "$build" -type f -name 'bench-*' -executable -print -quit)
    if [[ -n $measurement ]]; then
      printf 'Unexpected measurement executable in %s: %s\n' "$mode" "$measurement" >&2
      exit 1
    fi
  fi
  if [[ $mode != sdk-only ]]; then
    DESTDIR="$build/stage" cmake --install "$build"
    "$kit/initdb" -D "$build/data" --no-sync --no-locale --encoding=UTF8 > /dev/null
    "$kit/postgres" --single -D "$build/data" -c "extension_control_path=$build/stage$("$kit/pg_config" --sharedir)" -c "dynamic_library_path=$build/stage$("$kit/pg_config" --pkglibdir):\$libdir" postgres <<< $'CREATE EXTENSION harness;\nSELECT extversion FROM pg_extension WHERE extname=\'harness\';' > "$build/catalog.log" 2>&1
    if rg 'ERROR:|FATAL:|PANIC:' "$build/catalog.log"; then exit 1; fi
    rg -F "extversion = \"$version\"" "$build/catalog.log"
  fi
  echo "PASS: $mode"
done
