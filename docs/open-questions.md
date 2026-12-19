# Bootstrap questions

These questions were recorded during bootstrap. The
[phase tracker](../evidence/manifests/phase-status.json) records the outcomes.

| Owner | Unresolved decision or prerequisite | Required at gate |
| --- | --- | --- |
| Phase 2 | How do the scoped TLA+/Alloy models map to Core3 states, outcomes and fairness premises? The pinned tools and temporal checks on this host are already proven at smoke scope. | Executed model-specific safety, liveness and expected counterexamples; explicit assumptions and discrepancies. |
| Phase 3 | What internal SQL entry points, identity and role/transaction rules, definition/replay semantics and JSONL fields expose the contract? | One versioned test protocol with explicit SQL/session mapping and runnable independent checks. |
| Phase 5 | Which transaction/locking mechanism implements each invariant on PostgreSQL 19? The server and headers are provisioned independently of the CMake-built extension. | Actual `CREATE EXTENSION harness`, atomic separate-session behavior and restart/fault evidence on the pinned server. |
| Phase 6 | What representative workloads, concurrency, measurement budget and instrumentation will surface costs? | Declared reproducible methodology and executed measurements of the loaded module. |
