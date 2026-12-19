# Core3 acceptance suite

The suite drives a real PostgreSQL 19 extension through the [v1 SQL contract](protocol/SQL.md) and [JSONL bridge](protocol/README.md). The driver does not decide transitions, permissions, retries or evidence sufficiency. Fixture roles and commands are in [fixture.md](protocol/fixture.md). The controlled recipient is a separate test-only process and durable file; its fault controls are not native harness calls.

From the repository root:

```sh
just setup-core3
bash oracle/lean/oracle.sh build
python3 -I -B tests/run.py oracle       # frozen Lean, generated histories and formal negative controls
python3 -I -B tests/run.py reference    # static runtime trace contracts and changed-behavior controls
python3 -I -B tests/run.py simulator    # sender/recipient fault triggers and independent persistence
just setup-postgres
python3 -I -B tests/run.py driver       # actual PostgreSQL sessions and recovery, no harness installed
python3 -I -B tests/run.py absent       # must fail: 3, CREATE EXTENSION reports SQLSTATE 0A000

# Phase 5 and later:
just build
python3 -I -B tests/run.py integration
python3 -I -B tests/run.py stress
python3 -I -B tests/run.py fuzz
```

The driver fixture control installs stock staged PL/pgSQL and uses an ordinary PostgreSQL table to check the harness infrastructure, not to simulate the extension. A successful oracle/reference/simulator control is not a database integration pass. Formal mutations perturb actual Lean responses before the normal checks; runtime-only mutations feed changed reference observations into the same isolated trace validator as the positive reference. Neither substitutes a passing candidate for the product. A crash, malformed fixture or absent extension is never counted as mutant detection.

Integration, stress and fuzz stage the CMake installation under a fresh checkout-local directory and execute `CREATE EXTENSION harness` on a private Unix socket. They have no skip or mock fallback and do not use an existing installation. All use real backend sessions, `fsync=on` and `synchronous_commit=on`. Default `pg_config` and build directory are the repo-owned PostgreSQL 19 kit and `build/`; `--pg-config`, `--build-dir` select an explicit instrumented build. `--keep` retains the ignored cluster/recipient/log artifacts for diagnosis. Integration checks paired mailbox outcomes and the two-worker recovery case, then runs the three SQL compositions on the same loaded binary.
