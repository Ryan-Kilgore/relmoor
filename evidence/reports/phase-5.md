# Phase 5 — loaded PostgreSQL extension receipt

`just setup-postgres` exited 0 with PostgreSQL 19.0 and matching server headers from the pinned checkout-local kit. Source SHA-256 `a89fd70efbad6a08c7dbed8d4872e3af30170d9e5ca9dc7906523be95b4e692d`; see [`setup-postgres.sh`](../../scripts/setup-postgres.sh) for the M4/Bison/Flex pins. CMake 4.3.0, Ninja 1.13.2, GCC 16.2.1. `just build` exited 0 using the pinned `pg_config`, `RelWithDebInfo`, and an ELF x86-64 C++ `MODULE`; no link to libpq. The expected native magic/function-info exports and both C routines were present. Digests:

| Artifact | SHA-256 |
| --- | --- |
| `build/harness.so` | `684fb6cbc34365eac62b9b391368f49445fa8a4b6a472f353c6037479e5dabd6` |
| `build/harness--1.0.sql` | `611572aced6c2cc8cca0d33be927a68dcab8fd5e961c6dca0c70f256054261be` |
| `.local/postgres/postgresql-19.0/bin/postgres` | `01a67fe711245b55ef42accfaa7fb5bcd240ab0503061d17a06f100090536613` |

## Frozen integration execution

From the checkout root, `python3 -I -B tests/run.py integration --keep` exited 0. It staged `cmake --install build` under a private checkout-local fixture, used real PostgreSQL `CREATE EXTENSION harness` over a Unix socket, with `fsync=on` and `synchronous_commit=on`, and ran:

```text
PASS runtime mailbox: paired FIFO/cancel rows against Lean after immediate restart
PASS runtime: concurrent_claim
PASS runtime: rollback
PASS runtime: lost_receipt
PASS runtime: strong_fence
PASS runtime: weak_fence
PASS runtime: refund_generation
composition SQL demos (coding, durable, nested): harness.so sha256=684fb6cbc34365eac62b9b391368f49445fa8a4b6a472f353c6037479e5dabd6
PASS PostgreSQL integration
```

- The rollback probes use separate writer and auditor sessions, compare complete committed projections/operations/reservations/history before, during and after claim and successful settlement rollback, then retry settlement. A killed backend rolls back an open claim. Concurrent `claim` has one winner; narrow native generation and original-login guards reject stale or other principals even through direct SQL. Private tables and receipt ingress are not available to workers.
- The two-worker run proves committed intent visible with the dispatch session idle during paused recipient work. Recipient restart preserved pending work. Physical effect and lost receipt occurred before immediate server restart; the reopened logical operation kept its obligation and reported `unknown`. The next attempt deduplicated, stale authority raced settlement without mutating state, and the public report advanced independently of discharge. A completed run still had its open obligation until separately fenced/drained evidence. Fenced and unfenced delayed requests diverged; negative readback and local revoke alone did not prove anything definite. Old refunds did not release fresh reservation credit.
- The three SQL composition files under [`tests/demos/`](../../tests/demos/) ran in coding/ReAct, durable and recursive order on the same staged digest above. The frozen assertions checked original revision A versus new B, observation guard and child-specific join readiness, atomic bounded fork, ordered nested results, structural history links and recorded replay with exact observations and no change to history or recipient call/effect counts.

After the integration run, restarted its retained `--keep` fixture and queried `harness.inspect` and `harness.replay` as `audit` with pinned `psql -X -qAt -v ON_ERROR_STOP=1`. The [exact query outputs](phase-5-witnesses.jsonl) retain the retry/settlement chain, explicit receipt bodies, two coding revisions, durable result and nested reservation links. Operation 6 retained attempt 4 (`work_a`, generation 1) and attempt 34 (`work_b`, generation 2); final report `committed`, obligation `discharged`, `firstAttempt: 4`. Nested result was `[["left result","right result"],"peer result"]`. Witness file SHA-256 `4223cdbca168726b5e4f1824e3ef302343b1768c934ae6a65f5544b6b0eb3227`.

## Supplementary loaded checks

- `python3 -I -B tests/run.py stress`: exit 0, same binary, seed `0xc03`, 24 rounds/claims/physical effects, three backend terminations, one immediate server restart, 48 mailbox processed and 24 withdrawn.
- `python3 -I -B tests/run.py fuzz`: exit 0, same binary, seeds `0xc03a`–`0xc03d`; each 128 mailbox steps paired against Lean, 32 valid and 32 invalid definitions, with atomic failed publication and pinned-guard checks.
- Separate throwaway `python3 -I -B -` fixture against the same build: queried `pg_extension` (`1.0`, server `190000`), `pg_get_loaded_modules()` (`harness`, `1.0`, `harness.so`) and `/proc/<admin-backend>/maps` for the staged library location. Then `harness.transfer({operation,worker})` via direct SQL denied unauthorized actor/target, rolled back invisibly, committed to B at the next generation, recovered after immediate stop, rejected A's stale generation (`55000`) and matching generation on the wrong login (`42501`), and dispatched as B. `inspect` linked the transfer event and target login OID. This additional addressed transfer is not claimed as a frozen driver API case.
- In the same fixture, admin injected `generation=9223372036854775807`; `revoke` failed with `22003` and left the full snapshot unchanged. At `REPEATABLE READ`, opened a fixed snapshot before another worker appended history; a second claim for another operation of the same run failed at the unique prior constraint (`23505`). After rollback, a new transaction claimed successfully and the prior chain remained linear. These were loaded fault-boundary probes, not claims about unbounded progression or an exhaustive isolation proof.

Trusted bootstrap, oracle and acceptance protected paths matched the anchors in [Phase 4](phase-4.md) via `git diff --exit-code`. Both manifest digest checks passed; `scripts/gates/check-freeze.sh` exited 0 (102 reference, eight oracle, 22 acceptance files). Phase 6 still requires sanitizer, hardening review, and workload profiling evidence.
