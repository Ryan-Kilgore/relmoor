# Assumptions and required evidence

These are premises to state and verify, not production guarantees inherited from Lean. The [matrix](verification-matrix.md) assigns concrete cases.

| Premise | Evidence or consequence |
| --- | --- |
| Bounded generation tags | State the allowed live/delay window and tag space (including `0 < H` and `H + D ≤ M` where applying `FenceTags`). Exercise wrap and too-old authority; do not silently assume old generations are fresh. |
| Retention and identity | Specify key scope, reuse and retained history. Lost history is not evidence of never applied. Exercise eviction and reconciliation with an ambiguous observation. |
| Recipient contract | Declare fencing, durable idempotency, authoritative readback, quiescent acknowledgment and cancellation per recipient. Exercise absence of each relied-on capability; preserve `unknown` when evidence cannot distinguish outcomes. Simulator behavior proves nothing about an arbitrary real recipient. |
| Observation and interference | Admit only projected evidence; state shared invariants and peer stability. Exercise private-state nonleakage and peer interference. Core3 is not a complete security/isolation proof. |
| Addressed supply and fairness | Identify the events advancing each obligation and the exact fairness/supply premises under which progress is claimed. Exhibit starvation without them. Aggregate activity is not addressed supply and there is no unconditional time bound. |
| PostgreSQL durability and isolation | Define the server settings and fault boundary; verify real separate-session rollback, concurrent claim/settle, backend loss, server restart and recovered state/history. A recorded acknowledgment must reflect durable commit; a Lean `Dur` field cannot establish this. |
| Dispatch faults | Exercise lost, delayed and duplicate delivery/receipt across durable intent and settlement. External effects do not roll back with local transactions; preserve uncertainty and obligations at those boundaries. |
