# Substrate architecture

This design describes the completed substrate phases. For the public server,
start with [the application architecture](../application/ARCHITECTURE.md),
[recovery](durability.md), and [connection flow](protocol.md).

The test-only JSONL driver calls internal SQL through real PostgreSQL sessions. PostgreSQL loads the C++ module with `CREATE EXTENSION harness` and owns the authoritative schema, transactional transitions and durable obligations. The core does not make SQL client/server round trips inside a logical transition. A controlled, external recipient exercises effects that are not atomic with the database: commit dispatch intent, perform the effect outside the transaction, and settle from current authority and evidence in a later transaction.

## What belongs in SQL and C++

Prefer PostgreSQL's relations, constraints, indexes, MVCC and locks. Make readiness, permissions, dependencies, transitions and scheduling policy declarative over one shared model. C++ supplies the smallest common primitive that ordinary PostgreSQL operations cannot adequately express. It does not maintain a second state machine, storage engine or transaction manager. The same shared module must run all three SQL-defined control patterns in the [verification matrix](verification-matrix.md). Approximately 400–500 readable SQL lines for a small harness is an aspiration, not a limit or acceptance test. Schema, locking and SQL signatures are decided in the gated phases.

Build the in-process module with CMake against matching PostgreSQL 19 server headers. Keep a thin [PostgreSQL-compatible ABI](https://www.postgresql.org/docs/19/xfunc-c.html#EXTEND-CPP) with `PG_MODULE_MAGIC` and C-linkage entry points. Do not let C++ exceptions escape or let PostgreSQL `ERROR`/`longjmp` cross live nontrivial C++ destructors. Measure costs on the loaded module; prioritize correctness, then eliminate redundant serialization, allocations, copies and scheduling hops.

## Extensibility boundaries

General durable object identities and immutable revisions should permit later per-execution workspace views, isolated changes, transactional publication, discard and provenance. Local files may be materialized for tools but are not authoritative. Future deterministic context projections should retain selection reasons and input revisions. Neither a filesystem/materialization layer nor a context retrieval/formatting product is part of the first engine.
