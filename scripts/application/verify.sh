#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd -- "$root"
profile=${1:-check}
if (( $# > 1 )) || [[ $profile != check && $profile != development && $profile != release && $profile != server && $profile != --faults ]]; then
    echo 'usage: verify.sh [check|development|server|release|--faults]' >&2
    exit 2
fi
base=.local/application/verification
mkdir -p -- "$base"
if [[ ${RELMOOR_VERIFICATION_LOCKED:-0} != 1 ]]; then
    lock=qualification
    if [[ $profile == check ]]; then lock=model; fi
    exec flock --close "$base/.$lock.lock" env RELMOOR_VERIFICATION_LOCKED=1 "$0" "$profile"
fi
run_dir=$(mktemp -d "$base/${profile#--}.XXXXXXXX")
printf 'Verification logs: %s\n' "$run_dir"
source scripts/application/gate-results.sh

sanitizer() {
    local mode=$1 id label phase outcome code reason log rc
    capture "sanitize-$mode" "$just" app-sanitize "$mode"
    for phase in transport runtime; do
        id=$mode-$phase
        IFS=$'\t' read -r label _ outcome code reason < <(awk -F '\t' -v gate="$id" '
            $1 == "SANITIZER" && $2 == gate { print; exit }' "$run_dir/$log") || label=
        if [[ $label == SANITIZER ]]; then
            record "$id" "$outcome" "$code" "$log" "$reason"
        else
            record "$id" BLOCKED "$rc" "$log" "missing sanitizer phase result (wrapper exit $rc)"
        fi
    done
}

unset RELMOOR_BUILD_DIR HARNESS_PG_BIN RELMOOR_PROVIDER_TEST_BASE_URL # fixtures set their own loopback address
just=${JUST:-just}

if [[ $profile != --faults ]]; then
    dependent pins '' scripts/application/check-verification-pins.sh
    dependent structure '' python3 -I -B scripts/application/check-structure.py
    if [[ $profile == server || $profile == release ]]; then
        dependent publication pins python3 -I -B scripts/application/check-publication.py
    fi
    dependent agent-turn pins python3 -I -B application/tests/audit_agent_turn.py "$run_dir/agent-turn.rows"
fi
build=.local/application/test-build
if [[ $profile == check ]]; then
    build=.local/application/model-build
    dependent build-fixture pins env RELMOOR_BUILD_DIR="$root/$build" scripts/application/build.sh fixture harness harness-m4-test
else
    dependent build-production '' scripts/application/build.sh production product harness-reactor-test
    dependent build-fixture '' scripts/application/build.sh fixture
fi
if [[ $profile != --faults ]]; then
    controls=()
    if [[ $profile == server || $profile == release ]]; then
        controls=(--negative-controls)
        dependent agent-turn-faults pins python3 -I -B application/tests/agent_turn_faults.py
    fi
    dependent agent-turn-catalog 'agent-turn build-fixture' python3 -I -B application/tests/server_v2_suite.py \
        --build "$build" --formal-rows "$run_dir/agent-turn.rows" "${controls[@]}" formal
fi
if [[ $profile == check ]]; then
    printf 'Verification table: %s/gates.tsv\n' "$run_dir"
    exit "$result"
fi
if [[ $profile != --faults ]]; then
    if [[ $profile == release || $profile == server ]]; then
        dependent frozen-v1-audit pins scripts/gates/verify-core3.sh
        dependent corpus-v1.1 pins scripts/application/audit-corpus.sh
    else
        record frozen-v1-audit 'NOT RUN' - - 'release only' no
        dependent corpus-v1.1 pins scripts/application/audit-corpus.sh NegativeEvidence DurableLoss
    fi
    dependent oracle-build pins bash oracle/lean/oracle.sh build
    dependent settlement-oracle oracle-build python3 -I -B application/tests/settlement_oracle.py
    dependent oracle-v1.1 pins scripts/application/audit-corpus.sh --oracle-v11
    dependent v11-findings pins scripts/application/test-v11-findings.sh
    if [[ $profile == release || $profile == server ]]; then
        dependent frozen-oracle-acceptance oracle-build python3 -I -B tests/run.py oracle
        dependent build-substrate pins env RELMOOR_SUBSTRATE_BUILD=.local/application/substrate-build "$just" build
        dependent frozen-integration build-substrate python3 -I -B tests/run.py integration --build-dir .local/application/substrate-build
    else
        for id in frozen-oracle-acceptance build-substrate frozen-integration; do
            record "$id" 'NOT RUN' - - 'release only' no
        done
    fi
fi

# Product wire qualification targets HARNESS-LANES. Historical transcripts
# and pinned substrate fixtures remain independent of this generation.
if [[ $profile != --faults ]]; then
    dependent sql-function-identity pins python3 -I -B application/tests/sql_identity.py
    dependent networking-native 'pins build-production' "$just" app-networking-test native
    dependent networking-wire build-fixture scripts/application/test-networking-migration.sh wire-symbols
    dependent networking-http2 build-fixture "$just" app-networking-test http2
    dependent networking-reactor build-production "$just" app-networking-test reactor
fi
for scenario in native live runner persistence catalog ipc recovery streaming pressure buffered; do
    dependent "server-v2-$scenario" build-fixture python3 -I -B application/tests/server_v2_suite.py \
        --build .local/application/test-build "$scenario"
done

if [[ $profile == server || $profile == release ]]; then
    dependent server-v2-allocations build-fixture python3 -I -B application/tests/server_v2_suite.py \
        --build "$build" allocations
    if [[ ${status[server-v2-allocations]} == FAIL ]]; then
        cat "$run_dir/server-v2-allocations.log"
    fi
    dependent build-matrix pins scripts/application/check-build-matrix.sh
    dependent networking-pg-build pins scripts/application/test-networking-migration.sh pg-build
    for method in worker io_uring; do
        dependent "networking-pg-$method" networking-pg-build env RELMOOR_TEST_PG_IO_METHOD="$method" \
            timeout 260 scripts/application/test-networking-migration.sh pg-probe
    done
    dependent server-v2-m4 build-fixture python3 -I -B application/tests/m4_verification.py \
        --build .local/application/test-build
fi

if [[ $profile == release || $profile == server ]]; then
    dependent msan-allocator '' "$just" app-sanitize msan
    sanitizer asan
    sanitizer tsan
elif [[ $profile == development ]]; then
    for id in msan-allocator asan-transport asan-runtime tsan-transport tsan-runtime; do
        record "$id" 'NOT RUN' - - 'server and release profiles only' no
    done
fi

printf 'Verification table: %s/gates.tsv\n' "$run_dir"
exit "$result"
