import ProgressSynthesize
import TerminalExamples
import DA0Finite

namespace Core3.DA0
open SourceOracle SourceOracle.Synthesis.Terminal

-- Phase 3's menu puts query last. Put it first without changing which commands are offered.
private def queryFirst : List DA0Cmd := .query :: da0Cmds.erase .query

theorem query_first_same_menu (a : DA0Cmd) : a ∈ queryFirst ↔ a ∈ da0Cmds := by
  cases a with
  | query | service => decide
  | arrival p | finish p => cases p <;> decide

private def reports : List Bool := [false,true]
private def uncertain : List DA0State := [edgeA,edgeB]

private def queryForeverCtl : Moore (Action DA0Cmd Bool) DA0Obs Unit :=
  ⟨fun _ => .cont .query,fun _ _ => ()⟩

theorem query_forever_safe_certificate :
    certifyTerminalInitial da0Enum queryForeverCtl [(edgeA,())] [edgeA] () = true := by decide

theorem query_forever_no_rank (cert : List (DA0State × Unit)) :
    ¬ ∃ r, certifyRankInitial da0Enum queryForeverCtl cert r [edgeA] () = true := by
  rintro ⟨r,pass⟩
  obtain ⟨_,start,inv⟩ := certifyRankInitial_iff.mp pass
  have keep := inv edgeA () (start edgeA List.mem_cons_self)
  change _ ∧ ∀ o t, (o,t) ∈ da0Enum.successors edgeA .query →
    (t,()) ∈ cert ∧ r () < r () at keep
  have loop := (da0Corresponds.1.1 ..).mpr (da0Step.query edgeA)
  exact Nat.lt_irrefl _ (keep.2 _ _ loop).2

private def gfpSummary (H : Nat) (start : List DA0State) : Option (Bool × Nat × Nat × Action DA0Cmd Bool × Bool) := do
  let r ← Antichain.solve da0Enum (da0States H) queryFirst reports start
  some (certifyTerminalInitial da0Enum r.ctl r.cert start r.b0,r.reachable.length,r.cert.length,
    r.ctl.move r.b0,decide (r.ctl.update r.b0 (.answer false) = r.b0))

private def rankedSummary (initial : List DA0State)
    (sol : Option (Progress.RankedResult DA0State DA0Cmd DA0Obs Bool)) : Option (Bool × Nat × Nat × Nat) := do
  let r ← sol
  some (certifyRankInitial da0Enum r.ctl r.cert r.rank initial r.b0,r.reachable.length,r.cert.length,r.rank r.b0)

private def h1Exact := Progress.lfpSynthesize da0Enum (da0States 1) queryFirst reports uncertain
private def h1Ceilings := AntichainProgress.solve da0Enum (da0States 1) queryFirst reports uncertain

private def decisions (sol : Option (Progress.RankedResult DA0State DA0Cmd DA0Obs Bool)) :=
  sol.map fun r =>
    let f := r.ctl.update r.b0 (.completed true false)
    let t := r.ctl.update r.b0 (.completed true true)
    [(r.ctl.move r.b0,r.rank r.b0),(r.ctl.move f,r.rank f),(r.ctl.move t,r.rank t)]

theorem h1_gfp_accepts_query_forever :
    gfpSummary 1 uncertain = some (true,1,6,.cont .query,true) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem h1_lfp_chooses_service :
    (rankedSummary uncertain h1Exact).map Prod.fst = some true ∧
    (rankedSummary uncertain h1Ceilings).map Prod.fst = some true ∧
    decisions h1Exact = some [(.cont .service,1),(.stop false,0),(.stop true,0)] ∧
    decisions h1Ceilings = some [(.cont .service,1),(.stop false,0),(.stop true,0)] := by decide

#eval gfpSummary 1 uncertain
#eval (rankedSummary uncertain h1Exact,decisions h1Exact)
#eval (rankedSummary uncertain h1Ceilings,decisions h1Ceilings)

private def h2Start : List DA0State := [⟨-2,some true,2⟩,⟨0,some true,2⟩]
private def h2Ceilings := AntichainProgress.solve da0Enum (da0States 2) queryFirst reports h2Start

#eval gfpSummary 2 h2Start

#eval ((da0States 2).length,
  (AntichainProgress.layers da0Enum (da0States 2) queryFirst reports).map (List.map List.length),
  rankedSummary h2Start h2Ceilings)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem h2_lfp_accepts :
    (rankedSummary h2Start h2Ceilings).map (fun (ok,_,_,n) => (ok,n)) = some (true,3) := by decide

end Core3.DA0

namespace SourceOracle.Synthesis.Terminal.Examples

private def crashProgress (sol : Option (Progress.RankedResult State Command Observation Diagnosis)) :=
  sol.map fun r =>
    let q := r.ctl.update r.b0 .cut
    (certifyRankInitial (plant false) r.ctl r.cert r.rank [.before] r.b0,
      [(r.ctl.move r.b0,r.rank r.b0),(r.ctl.move q,r.rank q)])

private def crashExact (ds : List Diagnosis) := Progress.lfpSynthesize (plant false) states commands ds [.before]
private def crashCeilings (ds : List Diagnosis) := AntichainProgress.solve (plant false) states commands ds [.before]

theorem crash_progress :
    crashProgress (crashExact diagnoses) = some (true,[(.cont .attempt,1),(.stop .unknown,0)]) ∧
    crashProgress (crashCeilings diagnoses) = some (true,[(.cont .attempt,1),(.stop .unknown,0)]) ∧
    crashProgress (crashExact []) = none ∧ crashProgress (crashCeilings []) = none := by decide

#eval (crashProgress (crashExact diagnoses),crashProgress (crashCeilings diagnoses),
  crashProgress (crashExact []),crashProgress (crashCeilings []))

end SourceOracle.Synthesis.Terminal.Examples
