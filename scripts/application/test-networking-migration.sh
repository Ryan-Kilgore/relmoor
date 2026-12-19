#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd -- "$root"
state=$root/.local/application
variant=test-build
case ${1:-} in native|reactor) variant=build ;; esac
build=${RELMOOR_BUILD_DIR:-$state/$variant}

native() {
    local kit=${RELMOOR_NATIVE_DIR:-$state/native/current}
    if [[ ! -x $kit/bin/protoc ]]; then
        echo 'BLOCKED: provision the pinned native kit first.' >&2
        return 78
    fi
    local probe=$state/migration/native-qualification
    source "$root/scripts/application/clang.sh"
    harness_select_clang
    harness_cmake application/tests/native-probe "$probe" \
        -DRELMOOR_NATIVE_DIR="$(realpath -e -- "$kit")"
    cmake --build "$probe" --parallel "${RELMOOR_BUILD_JOBS:-4}"
    "$probe/core3-native-probe"
    "$probe/core3-json-probe"
}

wire() {
    for artifact in harness-wire-test harness-quic-test harness.so; do
        if [[ ! -r $build/$artifact || ($artifact != harness.so && ! -x $build/$artifact) ]]; then
            echo "BLOCKED: missing wire prerequisite $build/$artifact" >&2
            return 78
        fi
    done
    if [[ ${1:-} != symbols ]]; then "$build/harness-wire-test" proto/vectors.json; fi
    work=$(mktemp -d "$state/wire-migration.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
    for file in "$build/harness.so" "$build/harness-quic-test"; do
        readelf -d "$file" > "$work/elf"
        nm -C --defined-only "$file" > "$work/symbols"
        nm -D --defined-only "$file" > "$work/exports"
        if grep -Eq 'NEEDED.*libprotobuf' "$work/elf" ||
            grep -Eq 'google::protobuf::(Message::|Reflection::|DescriptorPool::)|descriptor_table_harness' "$work/symbols"; then
            printf 'Unexpected full Protobuf runtime: %s\n' "$file" >&2
            return 1
        fi
        if grep -Eiq 'NEEDED.*(libmsquic|libngtcp2|libpicotls|liburing)' "$work/elf" ||
            grep -Eq ' (ngtcp2_|ptls_|io_uring_|MsQuic)' "$work/exports" ||
            grep -Fq 'nlohmann::' "$work/symbols"; then
            printf 'Unexpected obsolete or exported private runtime: %s\n' "$file" >&2
            return 1
        fi
    done
    echo 'PASS: no obsolete/full runtime or private transport exports in the extension or native peer'
}

reactor() {
    if [[ ! -x $build/harness-reactor-test ]]; then
        echo 'BLOCKED: build harness-reactor-test first.' >&2
        return 78
    fi
    timeout 30 "$build/harness-reactor-test"
}

http2() (
    if [[ ! -x $build/harness-http-test ]]; then
        echo 'BLOCKED: build the fixture application and HTTP/2 driver first.' >&2
        return 78
    fi
    "$build/harness-provider-test"
    scripts/application/setup-http2-test.sh
    work=$(mktemp -d "$state/http2-migration.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
    scripts/application/identity.sh "$work/server"
    scripts/application/identity.sh "$work/other"
    python3 -I -B application/tests/networking_http2.py --driver "$build/harness-http-test" \
        "$work/server/tls.crt" "$work/server/tls.key" "$work/server/ca.crt" "$work/other/ca.crt"
)

provider() {
    http2
    python3 -I -B application/tests/server_v2_suite.py --build "$build" runner
}

pg_kit() {
    export HARNESS_PG_BIN=$state/postgresql-19.0-ssl-uring/bin
    export RELMOOR_BUILD_DIR=$state/networking-pg-build
    build=$RELMOOR_BUILD_DIR
}

pg_build() {
    pg_kit
    scripts/application/setup-postgres-networking.sh
    scripts/application/build.sh fixture
}

pg() {
    pg_kit
    local method
    for method in ${RELMOOR_TEST_PG_IO_METHOD:-worker io_uring}; do
        timeout 120 python3 -I -B application/tests/pg_lifecycle_v2.py --build "$build" --io-method "$method"
        timeout 120 python3 -I -B application/tests/networking_pg_kit.py --build "$build" --io-method "$method"
    done
    if [[ -z ${RELMOOR_TEST_PG_IO_METHOD:-} ]]; then
        timeout 120 python3 -I -B application/tests/server_v2_suite.py --build "$build" live
    fi
}

case "$#:${1:-}" in
    1:wire) wire ;;
    1:wire-symbols) wire symbols ;;
    1:reactor) reactor ;;
    1:pg) pg_build; pg ;;
    1:pg-build) pg_build ;;
    1:pg-probe) pg ;;
    1:transport)
        python3 -I -B application/tests/server_v2_suite.py --build "$build" native
        python3 -I -B application/tests/server_v2_suite.py --build "$build" live
        ;;
    1:http2) http2 ;;
    1:provider) provider ;;
    1:native) native ;;
    *) echo 'usage: test-networking-migration.sh {native|wire|wire-symbols|reactor|transport|http2|provider|pg|pg-build|pg-probe}' >&2; exit 2 ;;
esac
