# Phase 6 — measured profile

The [workload declaration](phase-6-profile-plan.md) was committed as `f1ebd1807866bd3c2453b19ae0260162bff0c6ee` before measuring. The final run, `python3 -I -B extension/tools/profile.py`, exited 0. It compared staged module and SQL digests for both fresh clusters against the release build. [Raw structured measurements](phase-6-profile.json) include PostgreSQL settings, allocator counters, per-stage exchanges and full timing summaries. Module SHA-256 `684fb6cbc34365eac62b9b391368f49445fa8a4b6a472f353c6037479e5dabd6`; install SQL `2ea4ce98eb2c8d366e21f0780dd1eb8c1829cd8b4608ea96edcfa3fc51fff8f8`.

## Durably settled throughput, stages and latency

The drain settled 128 effects per fresh cluster after 16 separate warm-up effects. Bounds: one logical operation per run, separate PostgreSQL worker sessions; SQLite recipient operations and evidence ingress are serial between dispatch and settle within each wave. A completion is a discharged settlement, not a run finish or an unconditional scheduling promise. Latencies are wall-clock at the client, milliseconds (nearest-rank p50 / p95 / p99).

| Measurement | One worker | Two workers |
| --- | ---: | ---: |
| Measured batch wall, ms | 2,039.213 | 1,926.908 |
| Durably settled operations/s | 62.769 | 66.428 |
| COMMIT-only latency (16 writing claims) | 0.892 / 1.199 / 1.199 | 1.364 / 2.199 / 2.199 |
| Claim | 1.186 / 1.439 / 1.640 | 1.882 / 2.429 / 2.887 |
| Dispatch | 1.189 / 1.499 / 2.208 | 1.868 / 2.202 / 2.333 |
| Record evidence | 1.706 / 2.045 / 2.369 | 1.645 / 2.006 / 2.422 |
| Settle | 1.505 / 1.815 / 1.901 | 2.216 / 2.704 / 2.766 |
| Claim submit to settle collect | 15.763 / 16.917 / 22.854 | 29.569 / 31.124 / 36.261 |
| Ready acknowledgment to claim submit | 1,157.388 / 1,942.467 / 2,013.678 | 1,097.150 / 1,832.651 / 1,903.760 |
| Lock wait age at release barrier (8 contests) | 0.591 / 3.020 / 3.020 | 0.487 / 2.772 / 2.772 |
| Contending revoke wall (8 contests) | 2.973 / 5.834 / 5.834 | 2.739 / 5.491 / 5.491 |
| Immediate stop/start, reconnect, ms | 469.505 | 459.348 |
| Recovery through verified revoke and drain, ms | 780.875 | 750.489 |
| Recorded replay latency (32 histories) | 0.165 / 1.263 / 4.450 | 0.140 / 0.942 / 3.679 |

Ready-to-claim includes the deliberately prefilled backlog, remaining prefill and earlier waves. Queued-call wall includes bridge scheduling and collection order; the two-worker staging is not identical to two independent end-to-end pipelines. The lock probe used `pg_blocking_pids` and `pg_locks.waitstart` to observe the exact holder in all eight transaction-ID waits per profile; its sampled wait age is a lower bound, not an estimated baseline. The single batches do not establish a variance estimate or general scaling target.

Each measured drain used **512 real PostgreSQL statement exchanges** (128 each of claim, dispatch, evidence and settle), **896 test JSONL driver exchanges** (queue and collect are two driver messages per single SQL query; no additional SQL hop), and **512 external fixture exchanges** (offer, deliver, fence, join). The extra 256 admission/enqueue SQL exchanges per profile were outside timing. No SQL transaction spanned the recipient; the simulator applied 128 physical effects per batch. Recovery started with eight queued and eight claimed; all 16 states/history matched after reconnect, and the eight pre-crash claims were explicitly revoked/reclaimed before draining. Replay had exactly 32 audit queries, matching recorded values and observations, with **zero** outbound calls or extra physical effects in either profile.

## WAL, flush, and allocator footprint

`fsync`, `synchronous_commit`, `full_page_writes` and `track_wal_io_timing` on; `fdatasync`, WAL compression off, 128 MB shared buffers. `pg_stat_wal` and `pg_stat_io` counters were flushed by participants and differenced over the measured drain. WAL bytes are logical records, I/O write bytes are actual written bytes; neither is eliminated by snapshot statistics. Observed nonzero WAL I/O deltas were for client backends.

| Counter delta or worker footprint | One worker | Two workers |
| --- | ---: | ---: |
| WAL records | 7,023 | 6,823 |
| Logical WAL bytes | 587,402 | 563,831 |
| WAL write calls / bytes | 513 / 4,792,320 | 511 / 4,767,744 |
| WAL cumulative write time, ms | 5.041 | 5.028 |
| WAL fsync count / time, ms | 513 / 450.818 | 511 / 440.460 |
| Allocated memory, before → after, bytes per worker | 3,654,400 → 3,588,864 | 3,654,400 → 3,588,864 each |
| Allocator blocks, before → after, per worker | 867 → 866 | 867 → 866 each |
| Used memory after, bytes | 2,450,936 | 2,450,904 and 2,450,824 |

Allocator figures came from `pg_backend_memory_contexts` in each same backend, outside the timed drain. They are retained allocated blocks, free chunks, and bytes; not cumulative `palloc` requests, RSS, or proof of zero per-operation allocations. WAL times are cumulative across the cluster and are not added to claim/settle wall time. Full replay necessarily reads the recorded observation sequence; ordinary work claims use indexed eligibility, not a full history scan. The harness has no additional network/scheduling hop within a logical transition. Most uninstrumented native work is borrowed binary JSONB inspection at publication and a token/OID comparison at dispatch/settle; PostgreSQL may detoast a value or allocate iterator state.
