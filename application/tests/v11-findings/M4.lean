import Core3FindingValue
import ResidualScopes

namespace Core3FindingM4
open Lean SourceOracle.ResidualScopes

private abbrev Store := Resource → Bool
private abbrev Act := Activity Resource Bool Bool
private abbrev Cfg := Config Resource Bool Bool

private def resources : List Resource := [.left, .right, .independent]
private def cells (s : Store) : List Bool := resources.map s
private def valuation (l r i : Bool) : Store
  | .left => l
  | .right => r
  | .independent => i

private def valuations : List Store :=
  [valuation false false false, valuation false false true,
   valuation false true false, valuation false true true,
   valuation true false false, valuation true false true,
   valuation true true false, valuation true true true]

private theorem listed (s : Store) : s ∈ valuations := by
  have eta : s = valuation (s .left) (s .right) (s .independent) := by
    funext q
    cases q <;> rfl
  rw [eta]
  unfold valuations
  cases (s .left) <;> cases (s .right) <;> cases (s .independent) <;>
    (repeat first | exact List.mem_cons_self | apply List.Mem.tail)

private theorem cellsEq (s t : Store) : cells s = cells t ↔ s = t := by
  constructor
  · intro h
    funext q
    cases q
    · exact congrArg (fun xs : List Bool => xs.headD false) h
    · exact congrArg (fun xs : List Bool => xs.tail.headD false) h
    · exact congrArg (fun xs : List Bool => xs.tail.tail.headD false) h
  · exact congrArg cells

private def sameEndpoint (a b : Act) (s : Store) : Bool :=
  decide (cells (b.run (a.run s).1).1 = cells (a.run (b.run s).1).1)

private def checkedAt (a b : Act) (s : Store) : Bool :=
  sameEndpoint a b s &&
    (decide ((a.run s).2 = (a.run (b.run s).1).2) &&
     decide ((b.run (a.run s).1).2 = (b.run s).2))

private theorem checkedAtSpec (a b : Act) (s : Store) :
    checkedAt a b s = true ↔ CommutesAt a b s := by
  simp only [checkedAt, sameEndpoint, Bool.and_eq_true, decide_eq_true_eq, cellsEq, CommutesAt]

private def checked (a : Act) (bs : List Act) : Bool :=
  bs.all fun b => valuations.all (checkedAt a b)

private def endpointOnly (a : Act) (bs : List Act) : Bool :=
  bs.all fun b => valuations.all (sameEndpoint a b)

private theorem checkedSpec (a : Act) (bs : List Act) :
    checked a bs = true ↔ Admitted a bs := by
  constructor
  · intro ok b hb s
    exact (checkedAtSpec a b s).mp (List.all_eq_true.mp (List.all_eq_true.mp ok b hb) s (listed s))
  · intro ok
    exact List.all_eq_true.mpr fun b hb =>
      List.all_eq_true.mpr fun s _ => (checkedAtSpec a b s).mpr (ok b hb s)

private def start : Cfg := ⟨fun _ => false, []⟩
private def leftWrite : Act := write .left true
private def rightWrite : Act := write .right true
private def independentWrite : Act := write .independent true
private def leftRead : Act := read .left
private def wholeLeft : Act := unconstrained leftRead
private def wholeIndependent : Act := unconstrained (read .independent)
private def cut : Cfg := ⟨start.contents, [leftWrite, rightWrite]⟩
-- Distinct occurrences of the same activity cross the independent write.
-- Their replies do not commute with each other, so FIFO attribution matters.
private def duplicateCut : Cfg := ⟨start.contents, [leftWrite, leftWrite]⟩
private def drained : Cfg := ⟨(leftWrite.run cut.contents).1, [rightWrite]⟩

private def runAt (a : Act) (c : Cfg) : Cfg := ⟨(a.run c.contents).1, c.residual⟩

private theorem namedTwoResiduals :
    Path start [.unknown leftWrite, .unknown rightWrite] cut ∧
    leftWrite.scope .left = true ∧ rightWrite.scope .left = false ∧
    Step cut (.ran independentWrite (independentWrite.run cut.contents).2) (runAt independentWrite cut) ∧
    (runAt independentWrite cut).contents .independent = true :=
  two_residuals_witness

private theorem duplicateReached :
    Path start [.unknown leftWrite, .unknown leftWrite] duplicateCut :=
  .next .defer (.next .defer .here)

private theorem admittedAcross (b : Act) (right : ∀ s, CommutesAt independentWrite b s) :
    Admitted independentWrite [leftWrite, b] := by
  intro x hx s
  rcases List.mem_cons.mp hx with (rfl | tail)
  · exact disjoint_commutes independentWrite leftWrite (by intro q; cases q <;> decide) s
  · obtain rfl := List.mem_singleton.mp tail
    exact right s

private def Crosses (b : Act) (s : Store) : Prop :=
    let a := independentWrite
    let leftFirst := replay [leftWrite, b] s
    let actionFirst := replay [leftWrite, b] (a.run s).1
    Path ⟨s, [leftWrite, b]⟩
      [.ran a (a.run s).2, .settled (actionFirst.2.headD []), .settled (actionFirst.2.tail.headD [])]
      ⟨actionFirst.1, []⟩ ∧
    Path ⟨s, [leftWrite, b]⟩
      [.settled (leftFirst.2.headD []), .settled (leftFirst.2.tail.headD []), .ran a (a.run leftFirst.1).2]
      ⟨(a.run leftFirst.1).1, []⟩ ∧
    actionFirst.1 = (a.run leftFirst.1).1 ∧
    (a.run s).2 = (a.run leftFirst.1).2 ∧ actionFirst.2 = leftFirst.2

private theorem crossed (b : Act) (s : Store) (ok : Admitted independentWrite [leftWrite, b]) :
    Crosses b s := by
  unfold Crosses
  have empty : Admitted independentWrite [] := by
    intro _ h _
    cases h
  exact ⟨.next (.run ok) (.next .settle (.next .settle .here)),
         .next .settle (.next .settle (.next (.run empty) .here)),
         commutes_with_word independentWrite [leftWrite, b] ok s⟩

private theorem distinctAcross : Admitted independentWrite cut.residual :=
  admittedAcross rightWrite fun s =>
    disjoint_commutes independentWrite rightWrite (by intro q; cases q <;> decide) s

private theorem duplicateAcross : Admitted independentWrite duplicateCut.residual :=
  admittedAcross leftWrite fun s =>
    disjoint_commutes independentWrite leftWrite (by intro q; cases q <;> decide) s

private theorem distinctOrderPaths : Crosses rightWrite cut.contents :=
  crossed rightWrite cut.contents distinctAcross

private theorem duplicateOrderPaths : Crosses leftWrite duplicateCut.contents :=
  crossed leftWrite duplicateCut.contents duplicateAcross

private theorem orderedDuplicateReplies :
    (replay duplicateCut.residual duplicateCut.contents).2 = [[false], [true]] := by decide

private theorem namedConflict :
    Path start [.unknown leftWrite, .unknown rightWrite] cut ∧
    (leftWrite.run (leftRead.run cut.contents).1).1 = (leftRead.run (leftWrite.run cut.contents).1).1 ∧
    (leftRead.run cut.contents).2 = [false] ∧
    (leftRead.run (leftWrite.run cut.contents).1).2 = [true] ∧
    ¬ Admitted leftRead cut.residual :=
  read_write_blocks

private theorem namedDeniedSteps (reply : List Bool) (d : Cfg) :
    ¬ Step cut (.ran leftRead reply) d ∧ ¬ Step cut (.ran wholeLeft reply) d :=
  conflict_and_unconstrained_no_step reply d

private theorem checkedNo {a : Act} {bs : List Act} (h : ¬ Admitted a bs) : checked a bs = false :=
  Bool.eq_false_iff.mpr fun yes => h ((checkedSpec a bs).mp yes)

private theorem conflictContrast : checked leftRead cut.residual = false ∧
    endpointOnly leftRead cut.residual = true :=
  ⟨checkedNo namedConflict.2.2.2.2, by decide⟩

private theorem wholeContrast : checked wholeLeft cut.residual = false ∧
    endpointOnly wholeLeft cut.residual = true ∧ checked wholeIndependent cut.residual = true :=
  ⟨checkedNo unconstrained_blocks, by decide, by decide⟩

private theorem wholeIndependentStep :
    Step cut (.ran wholeIndependent (wholeIndependent.run cut.contents).2) (runAt wholeIndependent cut) :=
  (safe_report_with_residuals wholeIndependent cut ((checkedSpec _ _).mp wholeContrast.2.2)).1

private theorem namedDrain :
    Path start [.unknown leftWrite, .unknown rightWrite, .settled (leftWrite.run cut.contents).2] drained ∧
    Step drained (.ran leftRead (leftRead.run drained.contents).2) (runAt leftRead drained) :=
  drain_lifts_block

private def resourceName : Resource → String
  | .left => "left"
  | .right => "right"
  | .independent => "independent"

private def scopes (c : Cfg) : List (List String) :=
  c.residual.map fun a => (resources.filter a.scope).map resourceName

private def orders (c : Cfg) : FindingValue :=
  let (s, a) := independentWrite.run c.contents
  let (actionFirst, actionFirstReplies) := replay c.residual s
  let (residualFirst, residualFirstReplies) := replay c.residual c.contents
  let (residualFirstThenAction, laterA) := independentWrite.run residualFirst
  let result (u : Store) (action : List Bool) (residuals : List (List Bool)) :=
    FindingValue.obj [("contents", FindingValue.encode (cells u)), ("action", FindingValue.encode action), ("residuals", FindingValue.encode residuals)]
  FindingValue.obj [("actionFirst", result actionFirst a actionFirstReplies),
    ("residualsFirst", result residualFirstThenAction laterA residualFirstReplies)]

private def twoResiduals : FindingValue :=
  let d := runAt independentWrite cut
  FindingValue.obj [("before", FindingValue.encode (cells cut.contents)), ("after", FindingValue.encode (cells d.contents)),
    ("reply", FindingValue.encode (independentWrite.run cut.contents).2),
    ("beforeScopes", FindingValue.encode (scopes cut)), ("afterScopes", FindingValue.encode (scopes d))]

private def observationConflict : FindingValue :=
  -- The read-first order is a raw application; namedDeniedSteps excludes it as a Step.
  let (readState, early) := leftRead.run cut.contents
  let (readFirst, laterSettle) := leftWrite.run readState
  let (settledState, earlySettle) := leftWrite.run cut.contents
  let (settleFirst, late) := leftRead.run settledState
  let result (s : Store) (r settle : List Bool) :=
    FindingValue.obj [("contents", FindingValue.encode (cells s)), ("read", FindingValue.encode r), ("settled", FindingValue.encode settle)]
  FindingValue.obj [("baselineRuns", FindingValue.encode (checked leftRead cut.residual)),
    ("endpointOnlyRuns", FindingValue.encode (endpointOnly leftRead cut.residual)),
    ("readFirst", result readFirst early laterSettle), ("settleFirst", result settleFirst late earlySettle)]

private def wholeResource : FindingValue :=
  let d := runAt wholeIndependent cut
  FindingValue.obj [("conflictingRuns", FindingValue.encode (checked wholeLeft cut.residual)),
    ("endpointOnlyConflictingRuns", FindingValue.encode (endpointOnly wholeLeft cut.residual)),
    ("independentRuns", FindingValue.encode (checked wholeIndependent cut.residual)),
    ("reply", FindingValue.encode (wholeIndependent.run cut.contents).2), ("contents", FindingValue.encode (cells d.contents)),
    ("beforeScopes", FindingValue.encode (scopes cut)), ("afterScopes", FindingValue.encode (scopes d))]

private def selectiveDrain : FindingValue :=
  let d := runAt leftRead drained
  FindingValue.obj [("beforeRuns", FindingValue.encode (checked leftRead cut.residual)),
    ("settled", FindingValue.encode (leftWrite.run cut.contents).2), ("read", FindingValue.encode (leftRead.run drained.contents).2),
    ("beforeRead", FindingValue.encode (cells drained.contents)), ("afterRead", FindingValue.encode (cells d.contents)),
    ("beforeScopes", FindingValue.encode (scopes drained)), ("afterScopes", FindingValue.encode (scopes d))]

def cases : List (String × FindingValue) :=
  [("m4-disjoint-commutation", FindingValue.obj [("distinct", orders cut), ("sameResource", orders duplicateCut)]),
   ("m4-two-residuals", twoResiduals),
   ("m4-observation-conflict", observationConflict),
   ("m4-whole-resource-conflict", wholeResource),
   ("m4-selective-drain", selectiveDrain)]

end Core3FindingM4
