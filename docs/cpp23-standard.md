# C++23 in RELMOOR

Use C++23 in the transport, SDK, extension, and native tests. Check library
support on the pinned build before depending on a new facility.

## 1. PostgreSQL error boundaries

PostgreSQL can leave a call with `longjmp`. Keep work that can raise
`ERROR` behind the C boundary in [extension/src/pg](../extension/src/pg/).
A PostgreSQL error must never skip a live C++ destructor. Catch C++ exceptions
before returning to C. Pass plain values, buffers, and explicit lengths
across the ABI.

Keep transaction cleanup with the backend that started the transaction.
If abort fails, retire the affected worker. Release locks and snapshots
before waiting on network I/O.

## 2. Allocation and measurement

Choose a lifetime for each buffer. A worker can retain its actor state,
reset request scratch storage, and release transaction memory at commit.
Supply each worker PMR container with a PostgreSQL-backed resource. Workers
set the default resource to `null_memory_resource()`. Resetting an arena
does not call the destructors of its objects.

The `server-v2-allocations` test intercepts `new` and `new[]` across whole
worker turns in `DbActor`, `IoActor`, and `Io` after warmup. The measured
paths must make zero such calls. Reuse hot protobuf messages and reserve
bounded storage before processing traffic. PostgreSQL memory context
allocations are outside this count. The separate `allocations-control`
probe reports non-hot operations such as listing and watching sessions.
Long labels and deterministic sorting of multiple labels can still
allocate in protobuf-lite. See the [measurement code](../application/tests/server_v2_suite.py)
and [release results](../evidence/application-v1/0.0.1/README.md).

## 3. Borrowing and ownership

Document when a view expires. A callback can borrow a received record for
the duration of the call. Copy the bytes that must outlive buffer reuse,
a transaction, or a worker generation. Retain a handle with its matching
release operation. Never assume a string view ends in NUL.

## 4. State and concurrency

Represent mutually exclusive phases with an enum or a variant. Use a
typed result for expected outcomes such as queue pressure or an expired
cursor. Check numeric mappings against the schema at compile time.
`just structure` checks the 1,000-line source limit, the eight-boolean
member limit, wire opcodes, execution phases, and fixture placement.

Use PostgreSQL atomics and locks for interprocess shared memory. Document
which worker publishes a record, which worker consumes it, and when each
can reuse its slot. Keep commit visibility and WAL flush separate when
deciding whether a reply can leave the worker.

## 5. Hot paths

Use typed SPI parameters and bounded output buffers. Check retained plans
with `just bench plans` on small and populated catalogs. Prefer a single
indexed lookup when retaining a generic plan. Test a custom plan for
joins. Measure CPU, WAL, memory, and latency against the same workload
before introducing a specialized data structure or additional copy.
