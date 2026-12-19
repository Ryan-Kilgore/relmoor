# Test suite integration interfaces

The entrypoint builds no mock database. An integration `Fixture` owns a fresh socket-only PostgreSQL 19 cluster, JSONL driver process and independent recipient process. Each test file receives `f` (`Fixture`) and uses standard Python imports relative to `tests/`; run from the repository root via the test entrypoint. `f` supports:

- `f.call(session, method, **args)` → JSON value; SQL error raises `SqlError` with `.sqlstate`.
- `f.sql(session, statement)` → `{columns,rows,tag}`; SQL error raises `SqlError`.
- `f.expect(sqlstate, session, method, **args)` → assert the actual call raises that SQLSTATE.
- `f.request(op, **fields)` → raw driver result (same error handling), for transaction commands, status, queued races and `collect`.
- `f.recipient(op, **fields)` → simulator result, not a PostgreSQL call; call `record_evidence` on the `receipt` session separately.
- `f.kill(session)` → terminate an actual backend from `admin` using its recorded PID and reconnect under the original role. Does not kill the server.
- `f.restart()` → hard server stop (`pg_ctl -m immediate`) then restart with the same data directory and reconnect named sessions. Simulator process is separate and not stopped.
- `f.restart_recipient()` → stop/start the recipient process over the same SQLite file.
- `f.sql_file(session, path)` → execute the fixture SQL file with pinned `psql` (`ON_ERROR_STOP=1`), return stdout. This uses another normal login connection.
- `f.binary_digest()` → actual currently staged `harness.so` SHA-256.
- From initialization, `admin`, `ctl`, `work_a`, `work_b`, `audit`, `receipt` and `outsider` are separate backend sessions with matching login roles. Use `f.request('connect', session=..., role=...)` for any additional one.

`run(f)` in a test module raises on first failed obligation. Use plain `assert ... , 'named-obligation'` or `AssertionError` with a specific invariant; protocol/infrastructure failure is not a mutant detection. Each suite invocation uses a new DB and distinct names, logical keys and fixture IDs within it. Use deterministic scheduling barriers (open transaction, async queue/collect, explicit timeout, recipient offer/deliver), not sleeps to simulate a crash/call completion. Independent oracle and reference trace suite modules must run without a database. They must assert expected observations and negative controls, not produce mock integration passes.
