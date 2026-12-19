# Measure server performance

Run the benchmarks from the checkout root after installing the
[host prerequisites](../../docs/toolchain.md). The benchmarks start disposable
PostgreSQL profiles and send requests over QUIC through a local provider
fixture.

| Command | Workload |
| --- | --- |
| `just bench` | Quick streaming and mixed timing workloads |
| `just bench full` | Idle and held-lock Ping, streaming, mixed tools, and replay |
| `just bench profile` | Performance attribution for the mixed workload |
| `just bench profile tools` | Warm signed turns with foreground perf stacks and PostgreSQL write profiles |
| `just bench tools` | Signed tool timing and separate traced captures |
| `just bench plans` | Query plans on small and populated catalogs |
| `just bench check` | Package, trace isolation, stage recording, and statistics checks |

Timing runs use split workers by default. Pass `--workers single` for
combined I/O and database work or `--workers both` for both layouts.
For example, `just bench quick --workers both --sessions 8` runs eight
streaming sessions per layout. The dedicated `just bench profile tools --chunks 8`
profiler uses a combined worker for a 128 KiB signed turn. Profiling requires
the host `perf` executable and kernel permissions for the selected events.

The command prints its output directory under
`.local/application/bench-runs/`. The timing and traced builds use separate
directories. Compare timing runs under the same workload, worker layout,
and PostgreSQL settings.

## Interpret a quick run

The default run warms each workload for 10 seconds and samples five
20-second epochs. After detaching the streaming clients, it waits for
the attachment count to reach zero before starting the mixed sessions.
Check the stream and signed-tool audit files before
reading timing numbers. A completed quick run is a diagnostic. It cannot
establish a speedup. Inspect the qualification field, frequency checks,
swap activity, and censored probes before comparing measurements.

The mixed workload schedules a Ping every 100 ms. It tracks up to eight
probes by request ID so that one dropped datagram leaves room for later
samples. Continuous mode keeps one outstanding probe. The mixed client
uses a 10-second request deadline and censors late replies. A complete
turn has a separate 60-second deadline. A lost probe remains counted
against the epoch in which it was sent. The workload requires a Pong
while stream and tool turns are both active.

To diagnose datagram loss, run `HARNESS_BENCH_RELIABLE_PING=1 just bench`
and inspect `mixed/config.json`. This selects the reliable path for probes
while leaving preview datagrams enabled. Keep these runs separate from
the default datagram measurements.
