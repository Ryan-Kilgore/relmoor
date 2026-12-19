# Phase 2 — formal crossover receipt

## Inputs and TLC execution

`just setup-models` exited 0 and verified upstream TLA+ v1.7.4 (`tla2tools.jar` SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`, TLC 2.19 revision `5a47802`) and Alloy 6.2.0 (`alloy.jar` SHA-256 `6b8c1cb5bc93bedfc7c61435c4e1ab6e688a242dc702a394628d9a9801edb78d`). Java was OpenJDK 25.0.5. Model inputs: [`Mailbox`](../../models/tla/Mailbox.tla) `fbf276c1188ba960d9674f61a2df70f25d2af4720986307b440863ebb351e901`, [`Recovery`](../../models/tla/Recovery.tla) `2b2127778c8fe608db594b76285f57624ecb044dea13d2782c87246760ab67ea`, [`Supply`](../../models/tla/Supply.tla) `00a9231e49ce883910ff5b84510f0fa53596497265fda981b0671bb93e057955`, [`Crossover.als`](../../models/alloy/Crossover.als) `d00061200d701fef468d6c7cee2de8b4877eb9c6860ef1dcf18b2ffb014b6b18`.

From a new checkout-local ignored scratch directory, with `root` the physical checkout root, executed for each row:

```sh
java -Xmx512m -XX:+UseParallelGC -cp "$root/.local/model-tools/tla2tools.jar" \
  tlc2.TLC -workers 1 -seed 1 -fp 0 -metadir "$config-state" \
  -config "$root/models/tla/$config.cfg" "$root/models/tla/$model.tla" > "$config.log" 2>&1
```

| Model | Config | Exit | States generated / distinct | Checked result or witnessed cut |
| --- | --- | ---: | --- | --- |
| Mailbox | `MailboxFair` | 0 | 325 / 54 | Capacity, durable acceptance and exclusive disposition; `EventuallyResolved` under weak fairness of FIFO service |
| Mailbox | `Mailbox` | 13 | 325 / 54 | Same property without service fairness: accepted work stays queued under stuttering |
| Mailbox | `MailboxWitness` | 12 | 9 / 9 at witness | `NeverWorkFirst` false after work then cancel admission |
| Recovery | `RecoveryFair` | 0 | 1,591 / 294 | At most one application, backed settlement, no early winner; `EventuallySettled` under the action-specific weak fairness below |
| Recovery | `RecoveryUnfair` | 13 | 1,591 / 294 | Same property without those fairness clauses: B applies but never settles |
| Recovery | `RecoveryWitness` | 12 | 1,401 / 278 at witness | `WitnessSplit` false: A applies, crashes losing receipt, B reclaims, deduplicates and becomes winner |
| Recovery | `RecoveryFence` | 12 | 241 / 74 at witness | `NeverRecipientFenced` false: installed recipient fence rejects delayed A |
| Recovery | `RecoveryNoFence` | 12 | 101 / 37 at witness | `NeverOldEffectWithoutFence` false: A applies after local timeout without the separate fence installed |
| Supply | `SupplyFair` | 0 | 85 / 23 | `BothEventually` and `LeftEventually` under weak fairness of peer ticks and each addressed supply |
| Supply | `SupplyUnfair` | 13 | 85 / 23 | `BothEventually` false: left completes, right obligation remains pending during active peer ticks |
| Supply | `SupplyLeftUnfair` | 13 | 85 / 23 | `LeftEventually` false: left stays pending through the `RightDefer`, `RightTick`, `RightTick` lasso |

Temporal runs explored the complete breadth-first state space; exit 12 runs are intentionally false named invariants used for reachability, not safety passes. Recovery fair adds `WF` separately for timeout, reclaim and each worker's dispatch, receive and settle. Recovery permits a single local crash before timeout, with at most one dispatch per worker and a separately installed two-generation recipient fence. Neither crash nor fence installation is assumed fair. Supply unfair variants keep weak fairness of `RightTick` but remove the addressed supply fairness. Mailbox has one work ID, capacity 2 and one cancel slot. None of the matched variants changes the initial state or transition relation. The [TLC receipt and actual counterexample states](phase-2-tlc.jsonl) retain observations, successor fields and lasso targets.

## Alloy

From the checkout root, with fresh ignored `results` and `xml` directories:

```sh
java --enable-native-access=ALL-UNNAMED -jar .local/model-tools/alloy.jar \
  exec -q -s sat4j -c '*' -t json -o "$results" models/alloy/Crossover.als
java --enable-native-access=ALL-UNNAMED -jar .local/model-tools/alloy.jar \
  exec -q -s sat4j -c PhysicalFirst -t xml -o "$xml" models/alloy/Crossover.als
```

Both commands exited 0. Independently compared each receipt entry with its expected kind and solution count: 11 SAT named witnesses/negative controls and five UNSAT assertions, all SAT4J and signed 4-bit integers. See [checker scopes, results and witness tuples](phase-2-alloy.jsonl) and [interpretation](../../models/alloy/README.md). The JSON CLI omits inherited snapshot relation fields from instance values; the XML witness comparison reads the actual `selected`, `acknowledgements`, `effects` and `first` tuples. No larger-bound or temporal theorem is claimed.

## Executable correspondence

Seven [saved Lean queries and responses](phase-2-oracle.jsonl) were executed against the Phase 1 pinned oracle, then replayed through `jq -c '.request' … | bash oracle/lean/oracle.sh run` and diffed against `.response` with `jq -cS`; exit 0. SHA-256 of that fixture: `892a72f3da30892c5d8d12aca3714b628b6d3bb86834dc62251af106c415be3a`.

Using the TLC command above, exported `Mailbox.dot` and `Supply.dot` from the respective fair configs by adding `-dump dot,actionlabels "$model.dot"`; both runs exited 0. Ran:

```sh
python3 -I -B models/tla/compare_lean.py "$graphs" "$recovery/RecoveryWitness.log" \
  "$xml/PhysicalFirst-solution-0.xml"
```

Exit 0. `mailbox-durable`: 54 TLC states, 324 labeled edges, 18 projected states and 126 distinct command/observation/successor triples. `compositional-cert`: 23 TLC states, 84 labeled edges, three projected states and eight distinct triples; 23 `RightTick` edges excluded as explicitly unmatched runtime-only activity preserving the projection. The script checks every row in both directions at each reachable matched projected vertex. The split cut agreed across Lean, the TLC witness and Alloy XML: one effect, first applier A, B acknowledges, B wins. In the Alloy witness these were `Effect$0`, `Attempt$1` and `Attempt$0` for `Operation$1`.

The [crossover mapping](../../docs/model-crossover.md) separates complete graph comparisons from the selected recovery/recipient/identity cuts. It identifies runtime-only generations, fairness and re-grant, and does not equate local timeout and recipient fencing, apply the Lean stop theorem to the TLC private state, or claim PostgreSQL rollback, recovery or runtime refinement.

## Trusted pins

Before advancing, bootstrap protected paths matched `69f3867a73cd33c4ae113f80f976176a79d88bf7` and the registered oracle, gate and manifest matched `d33893d56b71ad9334f05d7ac47f28bce0a3611a` by `git diff --exit-code`. SHA-256 check of the oracle manifest returned `OK` for the exact digest in [Phase 1](phase-1.md). `just freeze` exited 0: `PASS: core3-v1 (102 files)` and `PASS: lean (8 files)`.
