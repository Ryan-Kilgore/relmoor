# Working on RELMOOR

Read the [application contract](application/CONTRACT.md) with its
[adopted amendments](docs/decisions.md). The [roadmap](ROADMAP.md) separates
implemented features from proposals.

## Scope

- Work on the PostgreSQL 19 extension, transport, protocol, SDKs, and their
  tests. Applications and interactive frontends live in separate repositories.
- PostgreSQL owns scheduling, provider access, grants, settlement, and history.
  Keep runtime SQL in the backend. Never add a daemon, a libpq loopback, or an
  arbitrary SQL command to the wire protocol.
- Commit intent before external work. End the transaction before waiting on
  a provider or runner. A lost reply or cancellation leaves the outcome
  unresolved until evidence establishes it.
- Keep tool approval and the journal at the runner. Preserve request identity,
  attempt and generation checks, ordered context, and contiguous replay.

## Protected inputs

Do not edit `reference/core3-v1/`, `oracle/lean/`, `tests/`, `CONTRACT.md`,
`application/tests/oracle-v11/`, or freeze manifests outside the
[amendment process](docs/decisions.md#defect-amendment). Keep the completed
Phase 0 through 6 records intact. Put new evidence in `evidence/application-v1/`.
A proof about the Lean model covers only its stated assumptions and properties.

## Engineering

- Follow the [C++23 standard](docs/cpp23-standard.md). Use explicit
  PostgreSQL-backed memory resources for worker containers. Preserve zero
  ordinary C++ allocations on the measured worker paths after warmup.
- Keep transactions and PostgreSQL error recovery in `extension/src/pg/`.
  Use typed SPI on hot paths. Check plans on small and populated catalogs
  before retaining a join plan. Keep large output bytes in one place.
- Use the pinned yyjson parser with bounded pools, raw numbers, and duplicate
  key rejection on decoded bytes. Keep wire values in the schema and native
  lane definitions. Regenerate the Go bindings and opcodes when affected.
- Install dependencies under the checkout's ignored `.local/`. Use host
  packages for system tools. Avoid personal paths and neighboring checkouts.
- For delegated edits, supply scope, allowed paths, frozen inputs, and
  acceptance criteria. Isolate the edits and review the patch before integration.

## Checks

Run `just freeze` and `just structure` before integration. Run
`just app-verify server` for server changes and the
[Go checks](sdk/go/README.md#verify-the-sdk) for SDK or wire changes.
Compare replay, hashes, obligations, and failure cases before reporting a
performance change. See [verification](application/VERIFICATION.md).
