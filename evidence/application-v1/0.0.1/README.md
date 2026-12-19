# RELMOOR 0.0.1 candidate qualification

| Recorded check | Verdict |
| --- | --- |
| [Server integration](server-current.tsv) | **43/43 passed** with split workers as the default. No skips or blocks. |
| [Earlier benchmark tooling](bench-check-current.tsv) | **9/9 passed** for the measurement tools, not the CSV task. |
| [Timing with the previous default](workloads-current.tsv) | **Not qualified.** Both full runs failed host stability checks. The combined worker censored 6/1,000 periodic and 7/2,511 continuous probes. |
| [Live OAuth and independent CSV evaluation](live-acceptance.tsv) | **Not run.** Release acceptance remains incomplete. |

See the [verification procedure](../../../application/VERIFICATION.md) to repeat
the checks. The [RC1 record](rc1.md) describes an earlier candidate.

## Passing server run

`just app-verify server` ran on Fedora 44, Linux x86-64 7.3.6-200.fc44,
AMD Ryzen 7 PRO 7840U, PostgreSQL 19.0, Clang 22.1.8, CMake 4.3.0,
Python 3.14.10 and Go 1.26.11. The [server binary digests](builds-current.tsv)
use paths relative to `.local/application/`. The [earlier build and task
identities](builds-pre-split-default.tsv) predate the default change.

Production startup selected one database worker and a separate I/O worker.
Restarting with `RELMOOR_SPLIT_WORKERS=0` selected combined mode; `1`
restored split mode. The allocation test intercepted zero C++ `new` or
`new[]` calls over 522 whole worker turns on two workers. Its control
observed 132 calls over 457 turns. This measures steady-state C++ calls
after warmup, not PostgreSQL allocations.

With a held row lock, every build required 128 correlated Ping replies at
2.5 ms spacing, no early receipt or write, and one committed execution after
abort and exact retry. Sample 126 is the 127th of 128 observations sorted
from fastest to slowest (zero-based index 126). Only the ordinary build
requires this sample to be below 1,000,000 ns. Sanitizer timings are diagnostic.

| Held row lock | Replies | Sample 126 (ns) | Timing policy |
| --- | ---: | ---: | --- |
| Ordinary | 128/128 | 183,114 | Pass |
| ASan/UBSan | 128/128 | 1,093,524 | Diagnostic |
| TSan | 128/128 | 296,848 | Diagnostic |

The primary WAL flush test started the hold after session binding, excluded
the independent summary publisher and confirmed the PostgreSQL WAL writer
had stopped. Ordinary, ASan/UBSan and TSan runs all held Control, START and
replay output behind the primary WAL flush position while Ping progressed.
Releasing the hold delivered the output. Crashing the database worker
before release fenced the old association. This tests local durability,
not replication.

### Build and local correctness

`just setup`, `just app-build`, the fixture build, standalone `relmoor_sdk`,
frozen pins, structure, and publication checks passed. Regenerating the Go
protobuf with protoc 3.21.12 and protoc-gen-go 1.36.11 reproduced the tracked
bytes. Disposable controls rejected bad local links, profile residue, a secret
marker in a gzip member, corrupt archive, stale Go opcode, invalid executable,
and an escaping symlink. The scanner did not echo the synthetic credential.
A modified yyjson checksum failed at the normal native verification step.

`just app-transport-test` passed. Both `just demo` layouts saved cursor 2,
replayed from sequence 3, read the sample file, and checked one settled tool
attempt. The separate module and administrative pairing example reported
`RELMOOR 0.0.1, database ready=true` before and after restart. The Go module
check, tests, vet, QUIC race tests, delegated sandbox check, live PostgreSQL
fixture, runner fault fixture, and **local fixture** OAuth exchange passed.

The focused checks covered overlapping ASCII and UTF-8 matches, disjoint
and missing replacements, join on a failed cgroup drain, stale Preview after
route retirement, and an old Commit racing a held replacement Attach reply.
Benchmark checks covered send-epoch attribution across warm-up, measurement,
drain, an inclusive deadline, and reversed completion order.

## Interpreting the benchmark

The full timing battery has not been repeated since split workers became
the default. The earlier benchmark used disjoint physical core groups
(PostgreSQL logical CPUs 0–7; clients 8–15), synchronous commit on and no
diagnostic tracing. A focused
check of the new default ran the signed 16 and 128 KiB tool workloads in
timing and profiling modes with five one-second epochs each. All four
selected split workers. This was a configuration check, not a new timing
qualification.

The nine [tooling checks](bench-check-current.tsv) included the shared
probe classifier and signed tool correlation. `just bench quick --workers both
--sync on` and `just bench full --workers both --sync on` exited zero. In both
full layouts, idle, streaming, mixed, and replay metrics reported
`host_conditions_valid: false` and `invalid: host conditions failed`.
Frequency-stability checks rejected epochs even in the no-loss split layout.
The signed stream and tool audits and replay checks completed on both layouts.
The observations below are diagnostic; they establish no speedup or latency
qualification.

| Mixed workload | Layout | Sends | Pongs | Censored | Pongs overlapping both workloads | Audited tools |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Quick periodic | Single | 1,000 | 994 | 6 | 994 | 1,533 |
| Quick periodic | Split | 1,000 | 1,000 | 0 | 1,000 | 6,722 |
| Full continuous | Single | 2,511 | 2,504 | 7 | 2,495 | 1,568 |
| Full continuous | Split | 33,920 | 33,920 | 0 | 33,920 | 4,452 |

The full replay target verified 200 operations per layout with 48 audited
writer sessions per layout. The separate, intentional held-SQL-lock benchmark
censored one single-worker probe with a 750 ms **lower bound**, not an RTT;
split returned 5,000/5,000. Both lock fixtures recorded a committed execution
on release. This diagnostic is not counted as mixed-workload loss.

A censored probe had no qualifying reply by its deadline. The table uses
“Single” for the combined worker. Neither the censored probes nor the
successful replies establish a latency guarantee.

## Operator acceptance

The [operator procedure](../../../application/VERIFICATION.md#verify-a-live-provider)
uses production OAuth, per-attempt terminal consent, and a delegated sandbox.
The driver builds. The deterministic denial, EOF, cancellation, stale
approval, wrong-model, durable outcome and request-preservation tests passed. Scoped SQL
readback matched only the requested fixture execution. Fixture proof and missing
socket evidence were rejected; the wrapper refused nonterminal execution,
a fixture override, and an occupied port without stopping its listener.

**Not run:** real sign-in, approved coding, socket ownership during real
inference, independent 9/9 evaluation, and operator review of generated
assertions. No live trace, generated CSV files, or evaluator score is claimed.
No fixture or API-key substitution counts toward this gate.

## Historical integration failures

- [First integration](server-pre-tls-fix.tsv): 41 of 43 gates passed. The
  PostgreSQL SSL/AIO probes queried `pg_stat_activity` for the split listener,
  which has no database connection. The correction identifies the fixture's
  actual restarted listener and checks its postmaster parent, process title,
  and shared OpenSSL file identities. Focused TLS and authenticated QUIC passed
  with both I/O methods and both worker layouts.
- [Before the split default](server-pre-split-default.tsv): 42 of 43 gates
  passed. Only TSan runtime failed. With a held row lock it returned all
  probes but missed the strict 1 ms limit. The primary WAL flush test also
  timed out waiting for the batch marker. That log reported no ThreadSanitizer
  race. Neither the first integration's passing TSan test nor the traced
  diagnostic cleared this failure.
- Earlier allocation test: zero intercepted C++ `new` or `new[]` calls over
  479 measured whole worker turns across two workers. The control observed
  132 calls over 434 turns. PostgreSQL allocations are outside this boundary.

The earlier held row lock test required 128/128 replies at 2.5 ms spacing
and sorted sample 126 below 1,000,000 ns on every build. Ordinary and ASan
runs also checked no early receipt and abort followed by one exact retry.

| Historical run | Replies | Sample 126 (ns) | Scope |
| --- | ---: | ---: | --- |
| First integration, ordinary | 128 | 248,698 | Pass |
| First integration, ASan | 128 | 229,020 | Pass |
| First integration, TSan | 128 | 371,038 | Pass; other server gates failed |
| Traced `just app-sanitize tsan` | 128 | 463,942 | Timing pass; primary WAL flush test failed |
| Before split default, ordinary | 128 | 541,949 | Pass |
| Before split default, ASan | 128 | 262,174 | Pass |
| Before split default, TSan | 128 | 1,365,883 | Fail |

## Historical diagnostic traces

The traced and historical slow samples mostly had two file descriptor
wakeups and no timer wakeup. Those counts do not locate the TSan delay
in scheduling, kernel wait or the application. No timer change was made
on that evidence.

A shortened fixture-only datagram trace used 10 s warm-up and two 1 s epochs
with the default four streaming sessions, twelve mixed sessions and two
chunks. Before the change, the short run recorded 3 Pongs and 8 censors;
sampled Pongs expired in the server queue without a submitted Pong packet.
The longest sampled combined ingress visit was 34.519 ms, versus 1.116 ms
for replay. After limiting combined ingress to one logical batch per visit,
the same test recorded 20 Pongs and no censors; sampled ingress peaked at
7.643 ms. The second worker trace overflowed its bounded records; the
counts are from the complete drained benchmark CSV, not the trace. This
isolates an ingress contribution to the original loss, not the remaining
single-worker censors in the longer runs. The default worker, split budgets,
probe windows, TTL and censor thresholds were not changed by that change.

## Source correspondence

The passing server run used the third revision below. These private commit
IDs identify archived sources, not revisions fetchable from the public
repository. Each digest covers the complete Git tree listing except this
candidate receipt directory.

| Execution source | Private archive ID | SHA-256 of tree listing |
| --- | --- | --- |
| First integration and benchmark runs | `ea7244cc9790a266fc63a4e04196785844f8ed7c` | `c3ff9a05db5d56bca83d675e68efd75b37844059b398702c1e0d0a935105a5e7` |
| Integration rerun after TLS probe correction and wording updates | `a79359d1162b04d888009c7c50fa11c62713b629` | `dc154050c3d9c23b81ee352c235837238073157f2f70483868e488445f934323` |
| Split default, synchronized WAL fixture and sanitizer timing policy | `07ad588ae6cc794f1562e0e5b0f9ba64ee3fc1e0` | `0d6459c595c067ad371fabcb44bd47952fb962086888d934242538f37f55c704` |

**Identify the published source.** From the Git checkout root with GNU
tools, compare this result with [publication-tree.sha256](publication-tree.sha256).
It includes the revised guides and excludes this receipt directory.

```sh
git ls-tree -rz HEAD | LC_ALL=C grep -zv 'evidence/application-v1/0\.0\.1/' | sha256sum
```

**Compare with the tested inputs.** In Bash, exclude just the ten presentation
files and this receipt directory. Other Markdown, including the contracts,
stays in the comparison.

```bash
guides='README|application/(ARCHITECTURE|README|VERIFICATION)|sdk/(go/)?README'
guides+='|docs/(decisions-history|source-index|toolchain)|evidence/application-v1/README'
git ls-tree -rz HEAD |
  LC_ALL=C grep -zEv $'\t'"(evidence/application-v1/0[.]0[.]1/|($guides)[.]md$)" |
  sha256sum
```

The tested revision gives
`9cffca99679d1acc0cae19894f2a219f767149f956b4e2c7d8339fc67e112445`.
A match establishes identical remaining paths, modes and Git object IDs.
It does not independently prove execution or represent a new server run.
