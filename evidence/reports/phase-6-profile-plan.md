# Phase 6 profiling declaration (before measurement)

## Environment

Run the optimized, uninstrumented CMake/Ninja build (`just build`, PostgreSQL 19.0 pinned kit, GCC 16.2.1, `RelWithDebInfo`). Record the module and install SQL digests with the results. One local machine, Linux 7.3.4 x86-64, AMD Ryzen 7 PRO 7840U (8 cores, 16 logical CPUs), 30,761 MiB total RAM. Repo scratch, PostgreSQL WAL and simulator SQLite are on the same Btrfs filesystem backed by NVMe, `compress=zstd:1`, `discard=async`. No affinity, special power policy, or tuned target. Use socket-only fresh real clusters per measurement with `fsync=on`, `synchronous_commit=on` and WAL I/O timing enabled. Python `perf_counter_ns`: `CLOCK_MONOTONIC`. Results describe this workload and host, not a throughput target or general production scaling claim.

## Workload and sampling procedure

For **one** and **two** worker backends separately, use 16 independent warm-up runs and 128 measured runs on one small pinned graph. Each run exposes one queued effect with a unique generated logical key, fixed harmless payload and a strong controlled recipient. Populate all measured runs before starting the batch drain; save the committed-ready acknowledgments. Use fixed-width, balanced asynchronous SQL `queue`/`collect` waves for claim, dispatch and settle with target operations; the controlled external process performs SQLite-backed offer/deliver/fence/join between DB dispatch and settlement, and a separate receipt role writes evidence. Do not include setup/population/warm-up in drain throughput. Measure actual single SQL waits/wall times, not query count proxies. Report batch elapsed, operations/second, nearest-rank p50/p95/p99 for claim, dispatch, settle, recipient and ready-to-claim scheduling, and exact round trip counts for PostgreSQL and recipient independently. Ready-to-claim lag includes the prefill wait and is not a scheduler service guarantee.

Supplement each worker count with:

- 16 explicit durable claim transactions, timing `COMMIT` responses separately from `BEGIN`, claim, and setup. A thread barrier submits one or two independent writing transactions' commits together, using isolated client channels. No recipient work in an open transaction. Report nearest-rank commit distribution and round trips.
- Eight controlled same-operation contests: `work_a` holds the lock after uncommitted `dispatch`; a controller backend calls `revoke`. Wait until the server identifies that holder as the blocker, then release and collect the contender. Report server sampled wait age just before release, total contender wall time and release-to-collect time. This is deliberate contention, not a claim that normal independent waves always block or `SKIP LOCKED` claims wait on that row.
- PostgreSQL WAL bytes and `pg_stat_io` WAL write/fsync counts and times by backend type across measured drain. Stats are cluster-level, include background I/O and are not additions to elapsed latency. Ensure the sampled backends flush their stats.
- `pg_backend_memory_contexts` retained allocator totals, free bytes, allocator block and free-chunk counts from the respective worker sessions after warm-up and drain. These are footprint/capacity metrics, not cumulative counts of `palloc` calls; observation itself uses a small DB query outside the timed drain.
- Recovery cut: eight queued and eight durably claimed before immediate stop/start and reconnect. Wall time and verified state after crash recovery, then measure drain after the explicit revoke/reclaim of the eight known claims. Separate recovery time from processing time.
- 32 replayed measured runs with no live step/dispatch: standalone audit call wall-time distribution and count; confirm the simulator call/effect/queue sets do not change.

No workload parameter tunes an acceptance threshold. Keep the raw structured output and implementation-specific lock and allocation caveats. Rerun measurements if code affecting them changes after independent review.
