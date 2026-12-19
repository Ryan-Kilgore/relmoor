# Contribute to RELMOOR

Start with a checkout and the [host prerequisites](docs/toolchain.md). Use
the [server verification commands](README.md#verify-the-server) to check the
server before integration.

## Find the code

| Path | Responsibility |
| --- | --- |
| `extension/src/pg/`, `extension/sql/` | PostgreSQL entry points, transactions, schema, and installation SQL |
| `extension/src/runtime/`, `extension/src/session/` | Agent turns, worker coordination, and session delivery |
| `transport/`, `proto/` | QUIC transport and the wire schema |
| `sdk/`, `sdk/go/` | C++ and Go client and runner SDKs |
| `application/tests/`, `scripts/application/` | Server fixtures, build scripts, and verification gates |

## Choose a verification command

Run `just freeze` before integration. Use `just check` for the formal agent-turn and installed-catalog comparison
during development. Run `just structure` for file size, state shape, and
opcode checks. Use `just app-verify server` for server integration.
The driver prints the path to its `gates.tsv` and per-gate logs under
`.local/application/verification/`. See the
[verification profiles](application/VERIFICATION.md#verification-profiles) for
coverage and prerequisites.

## Preserve the verification baseline

Read the [working rules](AGENTS.md) and the
[application contract](application/CONTRACT.md) before changing runtime
behavior. Use the [amendment process](docs/decisions.md#defect-amendment) for
changes to the contract or frozen verification inputs. Keep new qualification
evidence under `evidence/application-v1/`. The [C++23 engineering
standard](docs/cpp23-standard.md) covers PostgreSQL error boundaries and
allocator ownership.
