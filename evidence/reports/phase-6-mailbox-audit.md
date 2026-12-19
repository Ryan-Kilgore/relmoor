# Phase 6 supplement — mailbox decision history

## Counterexample on `b591fc91e3`

A fresh PostgreSQL 19 fixture loaded `harness` and opened a mailbox with `capacity=2`, `reserve=1`. The controller admitted work 7, an auditor read `inspect({mailbox})`, and the controller submitted work 8. The second admission returned `{"tag":"environment","event":{"tag":"arrive","item":{"id":8,"tag":"work"}},"result":"refused"}`. A subsequent audit snapshot was identical: one event before, one after. Thus an observer could not distinguish a refused arrival from no arrival. The same state delta does not imply the same Lean observation. This violates the command/observation history obligation in [CONTRACT.md](../../CONTRACT.md#definitions-history-and-replay), not the FIFO or cancellation-reserve decision rule.

Preserve the [original Phase 6 receipt](phase-6.md) and its historical artifact digests. Correct the implementation and add a supplementary loaded regression; do not change the reference, oracle, frozen suite, or governing contract.

## Correction

`harness.mail` appends each successful call's mailbox ID, actor, command, target, and exact returned observation in the caller's transaction. Refused arrivals, failed withdrawals, empty service and deferrals are journaled even when the queue and dispositions are unchanged. A single mailbox row lock orders each observation with the store it came from. Queue mutations still version that row; no-op commands only append the event. `inspect` keeps its auditor privilege boundary and `mail_view` remains read-only. Wire shapes, scheduling rules, and the agent architecture are unchanged.

`python3 -I -B extension/tools/check_hardening.py --case mailbox_noop_audit` failed with exit 1 and `mailbox-audit-complete-observations` on the prior build: only the four state-mutating events survived. After `just build` it exited 0. The loaded regression verifies the rolled-back refusal never appears, no uncommitted changes are visible to a separate auditor, and all nine committed observations survive an immediate PostgreSQL restart with the exact arguments, actors, and order. The C++ binary remained `684fb6cbc34365eac62b9b391368f49445fa8a4b6a472f353c6037479e5dabd6`; generated install SQL is `f3b7fbdea6608396da84e4b4343add9993650532e8e49f86af7a3c1410835c08`.

## Replayed gates

`python3 -I -B tests/run.py integration`, `stress`, and `fuzz` each exited 0 on the corrected release. `python3 -I -B extension/tools/consumer_coverage.py` also exited 0 and matched all 2,432 loaded SQL mailbox branches in the two declared scopes against Lean. Both `extension/tools/sanitize.sh asan` followed by `extension/tools/check_sanitized.sh asan`, and the separate `tsan` pair, exited 0 on the same generated install SQL with no diagnostics. See the [captured executions](phase-6-mailbox-audit.log), including stock and instrumented regression passes.

`python3 -I -B extension/tools/profile.py` replayed the [declared workload](phase-6-profile-plan.md), with the corrected SQL digest verified in both fresh clusters. It measured 61.552 successful settlements/s for one worker and 65.234 for two (128 operations and zero replay dispatches per cluster); the [raw measurements](phase-6-mailbox-audit-profile.json) preserve the distributions and counters. This claim/settle workload does not measure the additional mailbox audit write.

Trusted bootstrap, oracle and acceptance/registry paths still match the three commits recorded in [Phase 4](phase-4.md). Both manifest digests were verified and `scripts/gates/check-freeze.sh` exited 0 (102 reference, eight oracle, 22 acceptance files). The original formal and architecture evidence remains unchanged.
