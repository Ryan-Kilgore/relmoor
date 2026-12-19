set shell := ["bash", "-eu", "-o", "pipefail", "-c"]
set positional-arguments

substrate_build := env("RELMOOR_SUBSTRATE_BUILD", "build")
pg_config := justfile_directory() / ".local/postgres/postgresql-19.0/bin/pg_config"

# List repository commands.
default:
    @{{ quote(just_executable()) }} --list

# Provision all checkout-local dependencies (network required on first run).
setup: setup-core3 setup-models setup-postgres
    scripts/application/setup-postgres-networking.sh
    scripts/application/setup-http2-test.sh
    extension/tools/sanitize.sh asan
    extension/tools/sanitize.sh tsan

setup-core3:
    scripts/setup-core3-toolchain.sh

setup-models:
    scripts/setup-model-toolchain.sh

setup-postgres:
    scripts/application/setup-postgres-networking.sh --stock

# Check the historical v1.0 and current v1.1 freezes without a toolchain install.
freeze:
    scripts/application/check-verification-pins.sh

# Check structural and type-discipline ratchets (file sizes, bool bags, raw opcodes/phases).
structure:
    python3 -I -B scripts/application/check-structure.py

# Check the public source inventory, links and generated Go opcodes offline.
publication:
    python3 -I -B scripts/application/check-publication.py

# Run the offline audit; optionally select modules and their dependencies.
audit *modules:
    scripts/gates/verify-core3.sh "$@"

# Build the base extension for the frozen integration suite.
build:
    @test -x {{ quote(pg_config) }} || { echo 'PostgreSQL 19 is not provisioned; run just setup-postgres.' >&2; exit 1; }
    bash scripts/application/clang.sh cmake extension {{ quote(substrate_build) }} -DPG_CONFIG={{ quote(pg_config) }}
    cmake --build {{ quote(substrate_build) }}

# Build the native PostgreSQL application.
app-build:
    scripts/application/build.sh production

# Run one tool-backed turn and reconnect from its saved cursor.
demo:
    scripts/application/build.sh fixture harness
    python3 -B application/harness/first_turn.py

app-start:
    scripts/application/cluster.sh start

app-stop:
    scripts/application/cluster.sh stop

app-restart:
    scripts/application/cluster.sh restart

# Run real OAuth and an approved CSV coding task in the operator terminal.
live-csv:
    scripts/application/live-csv.sh

app-transport-test:
    scripts/application/test-networking-migration.sh transport

app-networking-test *args:
    scripts/application/test-networking-migration.sh "$@"

app-sanitize mode:
    scripts/application/sanitize.sh {{ quote(mode) }}

# Audit the pinned research release and run both oracle versions.
app-corpus-test *modules:
    scripts/application/audit-corpus.sh "$@"
    bash oracle/lean/oracle.sh build
    python3 -I -B application/tests/settlement_oracle.py
    scripts/application/audit-corpus.sh --oracle-v11

# Run the v1.1 oracle witnesses and legacy regression suite against v1.1.
app-oracle-test:
    scripts/application/audit-corpus.sh --oracle-v11

# Check pinned source findings against independent bounded transition models.
app-v11-findings *args:
    scripts/application/test-v11-findings.sh "$@"

# Exercise isolated production-path cuts; failures remain nonzero.
app-fault-test:
    scripts/application/verify.sh --faults

# Compare the audited model to the installed catalog and signed settlements.
check:
    scripts/application/verify.sh check

# Qualify the server for integration.
verify:
    scripts/application/verify.sh server

# Benchmark quick (default), full, profile, tools, plans, or check. Pass workload flags after the mode.
bench *args:
    scripts/application/bench.sh "$@"

# Select check, development, server, release, or --faults.
app-verify profile="check":
    scripts/application/verify.sh {{ quote(profile) }}
