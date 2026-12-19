# Toolchain preflight

These smokes prove tool readiness, not Phase 2 model coverage or Phase 5 harness behavior. The full reference audit and counts are recorded separately in [the Phase 0 receipt](phase-0.md).

## Alloy and TLC

`scripts/setup-model-toolchain.sh` fetched the two upstream release artifacts, passed both SHA-256 checks, and placed them under `.local/model-tools/`. Java reported OpenJDK 25.0.5. Temporary fixtures and model-checker output were not retained in the source tree.

The TLC fixture starts at `x = FALSE`. Its only step requires `x = FALSE` and sets `x' = TRUE`. Both specifications allow stuttering (`Init /\ [][Tick]_x`); the fair one additionally assumes `WF_x(Tick)`. Both check `x \in BOOLEAN` and `<>(x = TRUE)` with deadlock checking disabled. From the fixture directory, ran `java -Xmx512m -XX:+UseParallelGC -cp "$jars/tla2tools.jar" tlc2.TLC -workers 1 -seed 1 -fp 0 -metadir "$mode-state" -config "$mode.cfg" Tick.tla` for `Fair` and `Unfair`, with `jars` the absolute `.local/model-tools` path. TLC 2.19 checked the complete fair state space (two distinct states) and exited 0, `Model checking completed. No error has been found.` The unfair version exited 13, `Error: Temporal properties were violated.`, with a stuttering counterexample. This was breadth-first temporal checking, not a safety-only run.

The Alloy fixture declares `sig Owner {}` and `sig Task { owner: one Owner }`. At exactly two tasks and two owners, `DistinctOwners` asks for two tasks with different owners; `NoOwner` asks for a task with no owner. `java -jar "$jars/alloy.jar" version` reported 6.2.0. `java -jar "$jars/alloy.jar" exec -q -s sat4j -c '*' -t json -o alloy-results Ownership.als` exited 0. SAT4J produced a JSON solution for `DistinctOwners` and none for `NoOwner`. Java 25 warned about native-access opt-in; the documented Alloy invocation enables it.

## PostgreSQL 19.0

`env -i HOME="$HOME" PATH=/usr/bin:/bin scripts/setup-postgres.sh` verified the four pinned source archives, built M4 1.4.21, Bison 3.8.2, Flex 2.6.4 and PostgreSQL 19.0, then exited 0 with `PASS: PostgreSQL 19.0 server headers and PGXS`. It used the host GCC/G++ 16.2.1 and GNU Make, not distro parser-generator or PostgreSQL packages.

In an ignored temporary directory, `make PG_CONFIG="$bin/pg_config"` built a PGXS shared module from `probe.cpp` (`PG_MODULE_MAGIC`, `PG_FUNCTION_INFO_V1`, `std::to_string`). `make PG_CONFIG="$bin/pg_config" DESTDIR="$work/stage" install` staged the module, versioned SQL and control file. `$bin` was the repo-local `.local/postgres/postgresql-19.0/bin`. Started a disposable `initdb` cluster via `pg_ctl -w start` using only a private Unix socket, staged `extension_control_path` and staged `dynamic_library_path`. `psql -X -qAt -v ON_ERROR_STOP=1` reported `server_version_num = 190000`, accepted `CREATE EXTENSION harness_pgxs_probe`, and `SELECT harness_pgxs_probe(12345)` returned `5`. After rolling back an insert, a separate session saw zero rows. A committed row survived `pg_ctl -m immediate -w stop` and restart; a new session read `5|5` (stored value and fresh native function result).

```text
PASS: PostgreSQL 19.0 PGXS C++ CREATE EXTENSION and SELECT=5; rollback count=0; after immediate restart=5|5
```

The disposable server, data, staged extension and sources were removed. This was not `CREATE EXTENSION harness`; the actual extension and frozen suite are still required in Phase 5.

### CMake and `just` cutover

`scripts/setup-just.sh` verified and installed `just 1.59.0` in `.local/bin/`. `just` listed the recipes, `just freeze` reported `PASS: core3-v1 (102 files)`, and `just build` in the current checkout exited 1 with the Phase 5 source diagnostic. `just setup-postgres` reused the checkout-local kit and verified PostgreSQL 19.0 and its server headers.

In an ignored temporary directory, copied the actual `Justfile` and ran `just build` against a disposable `extension/CMakeLists.txt`. CMake 4.3.0 and Ninja 1.13.2 built a prefixless C++ `MODULE` using the pinned PostgreSQL `pg_config`, with the server ABI exports and no `libpq` link. `DESTDIR="$work/stage" cmake --install build` staged the module, control file and versioned SQL. On a disposable socket-only PostgreSQL server using the staged search paths, `CREATE EXTENSION harness_cmake_probe` succeeded and `SELECT harness_cmake_probe(12345), current_setting('server_version_num')` returned `5|190000`. The server was stopped and the fixture removed. The production extension and `extension/CMakeLists.txt` are still Phase 5 work; the earlier PGXS result above is historical.

## Advisor

OMP 19.1.0 resolved the project `advisor` role to `openai-codex/gpt-6-luna:medium` without replacing inherited `default`, `smol` or `task` assignments. `omp models find gpt-6-luna --json` listed that provider/model. No advisor review or Goal Mode run was started, and no provider/authentication configuration was changed.
