# Server roadmap

## Included in 0.0.1

PostgreSQL schedules turns, calls the model provider, and records tool grants,
results, and replayable events. The Go and C++ SDKs connect clients and
workspace runners over [QUIC](proto/HARNESS-LANES.md).

The default layout uses one I/O worker and one database worker. Split mode
supports **up to eight database workers**. The concurrency tests exercise
two and four database workers, including worker loss during result delivery.
See [worker registration](extension/src/pg/pg.c) and
[the multi-worker tests](application/tests/m4_verification.py).

A turn can dispatch several independent tools. A write that conflicts with
outstanding work must wait. Results enter model context in call order even
when tools finish out of order. The [turn model](application/tests/server-formal/AgentTurn.lean)
and [PostgreSQL tests](application/tests/agent_turn_live.py) cover the rule
that one completion cannot resume a turn with open siblings.

## Proposals

These changes need a [contract amendment](docs/decisions.md#defect-amendment)
before implementation. Extend the model for any new guarantees.

| Proposal | What a test must demonstrate |
| --- | --- |
| Transactional tools inside PostgreSQL | Apply the mutation, record its receipt, and settle together. Roll back all three on failure. An exact retry returns the first result. The tool role cannot modify the ledger. |
| Remote runners | A replacement can reconcile a lost reply without repeating the effect. Stale grants cannot authorize new work. |
| Managed child agents | Preserve each child's reservation, causal history, and join obligations through cancellation and restart. |
| Cold storage | Archive a contiguous range, verify the stored bytes, and recover the original event order. Report the retained floor to clients with expired cursors. |

An archive manifest records a range. The release does not include a service
that copies events to cold storage or fetches archived content.
