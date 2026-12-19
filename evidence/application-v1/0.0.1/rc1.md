# Historical RELMOOR 0.0.1 RC1 qualification

Run on 11 December 2026 on Fedora 44, Linux x86-64. The builds used
PostgreSQL 19.0, Clang 22.1.8, CMake 4.3.0, Python 3.14.10, and Go 1.26.11.

**Local qualification remains incomplete. Live-provider acceptance is pending.**
The local OAuth exchange used fixture tokens. The interactive sign-in, approval flow, and
[CSV task](../../../application/VERIFICATION.md#verify-a-live-provider)
remain separate.

## Source identity

The SHA-256 of the Git tree listing excluding this receipt directory is
`c7a0292cedc0dddd37079848996ddedbdb5a567ee541ff04b6dd3dbc765b3185`.
The listing includes file modes, object IDs, and paths. Reproduce it from
the repository root with GNU tools.

```sh
git ls-tree -rz HEAD | LC_ALL=C grep -zv 'evidence/application-v1/0\.0\.1/' | sha256sum
```

The [publication manifest](../publication-baseline.tsv) checks 143 protected
entries. The verification pins and structure checks passed. The frozen
paths, manifests, and oracle inputs match the original publication candidate.

## Build and runtime

- A fresh clone fetched the pinned build inputs and completed `just app-build`.
  The C++ SDK also built separately. Formal qualification used checkout-local
  toolchains and cached inputs, including Lean and Mathlib.
- `just demo` passed with `RELMOOR_SPLIT_WORKERS` set to 0 and 1. Both runs
  closed at cursor 2, resumed at sequence 3, read the sample file, and
  checked one settled tool attempt in PostgreSQL.
- The [pairing example](../../../application/README.md) ran in an independent
  Go module. It observed version `0.0.1` and a ready database before and after
  restart. In split mode the same client sent a reliable Ping and opened
  a session. It reattached by session ID after PostgreSQL restarted.
- [Go checks](../../../sdk/go/README.md#verify-the-sdk) passed module and
  opcode verification, tests with cgo disabled, vet, loopback QUIC race
  tests, and the Linux shell isolation test. The PostgreSQL fixtures passed
  client and runner settlement, restart, replay, revocation, a snapshot
  grant, and the local OAuth exchange.

## Server and benchmark gates

**Release blocker.** Both complete server profiles passed 41 of 42 gates.
The ThreadSanitizer runtime test requires the 127th fastest of 128 warm
Ping round trips to take less than 1 ms while a database worker is blocked.
Every probe returned. Both full runs missed that latency target. No data
race was reported. The passing standalone rerun does not clear the failures.

| Run | Held-lock p99 | Outcome |
| --- | ---: | --- |
| Ordinary server fixture | 0.506 ms | Passed |
| AddressSanitizer | 0.242 ms | Passed |
| ThreadSanitizer in the original suite | 1.020 ms | Failed |
| Standalone ThreadSanitizer repeat | 1.316 ms | Failed |
| Traced live test with CPU affinity | 0.978 ms | Passed |
| Full ThreadSanitizer repeat with CPU affinity | 0.988 ms | Passed |
| Ordinary server fixture in full profile repeat | 0.778 ms | Passed |
| AddressSanitizer in full profile repeat | 0.957 ms | Passed |
| ThreadSanitizer in full profile repeat | 1.132 ms | Failed |

The pre-cleanup candidate's existing instrumented binary also missed the
target in a separate focused test (1.530 ms).

See [the measurements in nanoseconds](held-lock.tsv). Affinity and tracing
changed together. These runs do not isolate the cause of the variation.
The [assertion](../../../application/tests/quic_v2.cpp) and sample count
were unchanged. The CPU list below applies to this machine.

```sh
HARNESS_LIVE_PING_TRACE=1 taskset -c 4,6,8,10,12,14 just app-sanitize tsan
RELMOOR_BUILD_JOBS=6 JOBS=6 HARNESS_LIVE_PING_TRACE=1 taskset -c 4,6,8,10,12,14 just app-verify server
```

The [original server run](server.tsv), [server rerun](server-physical.tsv),
and [benchmark checks](bench-check.tsv) list the gate names, outcomes, and
exit codes from `just app-verify server` and `just bench check`. Reproduce them using the [verification guide](../../../application/VERIFICATION.md)
and [benchmark instructions](../../../application/benchmarks/README.md).
The full per-gate logs stay in the local build directory.

The allocation gate intercepted zero C++ `new` or `new[]` calls in
526 measured worker turns on the first run and 506 on the repeat. Each
run measured two workers. The separate control probe observed 141 calls
in 480 turns and 132 in 461 turns respectively. See the
[measurement boundary](../../../docs/cpp23-standard.md#2-allocation-and-measurement).
PostgreSQL allocations are outside these counts.

## Interpreting the benchmark

The initial candidate failed the mixed overlap check. In a short diagnostic
run a lost Ping blocked subsequent samples for 60 seconds. Aligning the
mixed client's request deadline with the 10-second censor threshold helped
one run complete. A repeat still had no Pong during mixed activity.

The final benchmark tracks up to eight independent periodic probes, each
with its own send time. The turn limit remains 60 seconds. All timed-out
probes sent during measurement still count against their original epoch.
The test still requires a Pong during concurrent streaming and tool work.

A separate run hit the 12-attachment limit between workloads. The streaming
client now waits for the server to report zero remaining attachments after
detach. A local regression run retired groups of 4, 12, and 4 streams
before reaching all 12 active mixed sessions.

Both final quick runs passed the stream and tool audits. Each used four
streaming sessions followed by twelve mixed sessions, a 10-second warmup
per workload and five 20-second measurement epochs. Both used
`synchronous_commit=on`. Operation audits include warmup and drain.
Pong and timeout counts cover the measured interval.

| Mixed workload | Audited tool operations | Pongs | Timed-out probes |
| --- | ---: | ---: | ---: |
| `just bench` | 605 | 9 | 80 |
| `just bench quick --workers split` | 5,739 | 1,000 | 0 |

**The default worker had frequent Ping timeouts under sustained mixed
load.** Use split workers for latency-sensitive concurrent sessions and
measure on your own host. Both runs failed the benchmark's host stability
checks. These are diagnostic counts. They cannot establish a throughput
improvement or a latency guarantee.

The [workload table](workloads.tsv) also includes the original candidate
(`initial`) and the intermediate one-probe client (`serial`). Those probes
use different pacing or deadlines. Keep these results separate from the
final `release` rows. A separate short split-worker test exercised
continuous Ping with one reconnect and no censored probes.

## Publication checks

The release review included tracked files and the contents of gzip and tar
archives. The token patterns found were synthetic OAuth fixtures. This
pattern check cannot rule out every secret. The historical evidence and
frozen imports retain original local paths. The build and runtime do not
depend on those paths.
