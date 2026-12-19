import DA0Finite
import DA0Bisim
import BoundedDisclosure
import TerminalAntichainSynthesize
import MemoryMerging

namespace Core3.DA0
open SourceOracle Synthesis

private def states := da0States 1
private def reports : List Bool := [false,true]
private def known : List DA0State := [⟨-2,some false,1⟩]
private def uncertain : List DA0State := [edgeA,edgeB]

/-- Check disclosure on the full raw command alphabet, before restricting
synthesis to an experiment in which every issued command is a completion. -/
theorem da0_h1_fragment : obsCellBound da0Enum.toEnumeration states da0Cmds 1 = false ∧
    sizePreserving da0Enum.toEnumeration states da0Cmds 1 = true := by decide

#eval ((da0States 1).length,(da0States 2).length)
#eval (obsCellBound da0Enum.toEnumeration states da0Cmds 1,
  sizePreserving da0Enum.toEnumeration states da0Cmds 1)

theorem da0_h1_singleton_post {B : List DA0State} (canonical : canon states B = B)
    (live : B ≠ []) (width : B.length ≤ 1) (a : DA0Cmd) (o : DA0Obs) :
    (postList da0Enum.toEnumeration states B a o).length ≤ 1 :=
  (sizePreserving_iff (da0States_nodup 1)).mp da0_h1_fragment.2 B canonical live width a (mem_da0Cmds a) o

theorem da0_h1_uncertainty_persists :
    (postList da0Enum.toEnumeration states uncertain .service (.completed true true)).length = 2 := by decide

private def completionCmds : List DA0Cmd := [.service,.finish true,.finish false]

private def ceilingWidths (cmds : List DA0Cmd) : List Nat :=
  (Terminal.Antichain.winning da0Enum states cmds reports).map List.length

private def summary (initial : List DA0State)
    (candidate : Option (Terminal.Result DA0State DA0Cmd DA0Obs Bool)) : Option (Bool × Nat × Nat) := do
  let r ← candidate
  some (certifyTerminalInitial da0Enum r.ctl r.cert initial r.b0,r.reachable.length,r.cert.length)

private def acSummary (cmds : List DA0Cmd) (start : List DA0State) : Option (Bool × Nat × Nat) :=
  summary start (Terminal.Antichain.solve da0Enum states cmds reports start)

#eval (ceilingWidths da0Cmds,acSummary da0Cmds known,acSummary da0Cmds uncertain)
#eval (ceilingWidths completionCmds,acSummary completionCmds known,acSummary completionCmds uncertain)

theorem da0_h1_antichain_accepts :
    (acSummary da0Cmds known).map Prod.fst = some true ∧
    (acSummary da0Cmds uncertain).map Prod.fst = some true ∧
    (acSummary completionCmds known).map Prod.fst = some true ∧
    (acSummary completionCmds uncertain).map Prod.fst = some true := by decide

private def decisions (cmds : List DA0Cmd) (start : List DA0State) (port : Bool) :=
  (Terminal.Antichain.solve da0Enum states cmds reports start).map fun r =>
    (r.ctl.move r.b0,r.ctl.move (r.ctl.update r.b0 (.completed port false)),
      r.ctl.move (r.ctl.update r.b0 (.completed port true)))

theorem da0_h1_completion_reports :
    decisions completionCmds known false = some (.cont .service,.stop false,.stop false) ∧
    decisions completionCmds uncertain true = some (.cont .service,.stop false,.stop true) := by decide

/-- Each extracted result is source-safe, not merely accepted on its own table. -/
theorem da0_h1_antichain_sound {start : List DA0State} {cmds : List DA0Cmd}
    {r : Terminal.Result DA0State DA0Cmd DA0Obs Bool}
    (found : Terminal.Antichain.solve da0Enum states cmds reports start = some r) :
    certifyTerminalInitial da0Enum r.ctl r.cert start r.b0 = true ∧
      ∀ s ∈ start, ∀ n, TerminalSafe da0Source r.ctl n s r.b0 :=
  Terminal.Antichain.solve_sound da0Corresponds (da0Closed 1 cmds) found

private def exactKnown := Terminal.synthesize da0Enum states completionCmds reports known

/-- Two distinct observations reach different scores, but both have the same
truthful terminal report. Merge their modes into one terminal ceiling. -/
private def mergedKnown := Terminal.Antichain.realize da0Enum states completionCmds reports
  [canon states known, canon states [⟨-5,none,0⟩,⟨-1,none,0⟩]] known

-- The Phase 2 pair trimmer needs only successor rows. Stops have no outgoing
-- edge, and are checked by the terminal certificate rather than by readiness.
private def physicalRows : Enumeration DA0State (Action DA0Cmd Bool) DA0Obs where
  permitted s
    | .cont a => da0Enum.permitted s a
    | .stop _ => false
  successors s
    | .cont a => da0Enum.successors s a
    | .stop _ => []

private def numberedMerge : Option (Numbered DA0State (Action DA0Cmd Bool) DA0Obs 2) := do
  let r ← mergedKnown
  if h : r.b0 ∈ r.reachable ∧ r.reachable.length ≤ 2 then
    let q := r.numberInto h.1 h.2
    some {q with cert := reachableCert physicalRows q.ctl q.cert known q.m0}
  else none

private def mergeSummary : Option (Bool × Bool × Nat) := do
  let q ← numberedMerge
  let f := q.ctl.update q.m0 (.completed false false)
  let t := q.ctl.update q.m0 (.completed false true)
  some (certifyTerminalInitial da0Enum q.ctl q.cert known q.m0,
    decide (f = t ∧ q.ctl.move q.m0 = .cont .service ∧ q.ctl.move f = .stop false),q.cert.length)

#eval (summary known exactKnown,summary known mergedKnown,mergeSummary)

theorem da0_h1_merge : summary known mergedKnown = some (true,2,3) ∧
    mergeSummary = some (true,true,3) := by decide

theorem da0_h1_merge_safe {q} (found : numberedMerge = some q) :
    ∀ s ∈ known, ∀ n, TerminalSafe da0Source q.ctl n s q.m0 := by
  have observed := da0_h1_merge.2
  simp [mergeSummary,found] at observed
  exact certifyTerminalInitial_sound da0Corresponds observed.1

end Core3.DA0
