import Core3FindingValue
import SharedRank

namespace Core3FindingM3
open Lean SourceOracle SourceOracle.SharedRank

private abbrev Mode := Bool × Bool × Option Bool
private abbrev Address := Cmd ⊕ Cmd

private structure Cut where
  state : State
  mode : Mode
  supplies : Nat
  deriving DecidableEq

private def initial : Cut := ⟨start, atStart, 0⟩
private def reducedCut : Cut := ⟨reduced, atReduced, 0⟩
private def finalCut : Cut := ⟨finished, (true,true,some true), 1⟩
private def peer : Obs := .inr true
private def rightDefer : Obs := .inr false
private def leftDefer : Obs := .inl .deferred
private def prepare : Obs := .inl .prepared
private def finish : Obs := .inl .finished

private def supplied (s : State) (a : Address) (o : Obs) (t : State) : Bool :=
  match a, o with
  | .inl cmd, .inl own => supplyLocal (s.1,s.2.1) cmd own (t.1,t.2.1)
  | _, _ => false

private theorem suppliedExact (s : State) (a : Address) (o : Obs) (t : State) :
    supplied s a o t = true ↔ composedSupply s a o t := by
  cases a <;> cases o <;> simp only [supplied, composedSupply, leftSupply, Bool.false_eq_true]

-- The composition gives exact addressed rows. All commands of the two local
-- enumerations are permitted; a controller stop takes no source step.
private def stepRows (restores : Bool) (c : Cut) : List (Obs × Cut) :=
  match composedCtl.move c.mode with
  | .stop _ => []
  | .cont a =>
    ((sharedComposeEnum left (right restores)).successors c.state a).map fun (o,t) =>
      (o, ⟨t, composedCtl.update c.mode o,
        c.supplies + (if supplied c.state a o t then 1 else 0)⟩)

private theorem rowCorrespondence (restores : Bool) :
    Corresponds (composedSource restores).toSource (sharedComposeEnum left (right restores)) :=
  sharedCompose_corresponds
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

private theorem rowSound {r : Bool} {c d : Cut} {o : Obs} (h : (o,d) ∈ stepRows r c) :
    ∃ a, composedCtl.move c.mode = .cont a ∧ (composedSource r).step c.state a o d.state ∧
      d.mode = composedCtl.update c.mode o := by
  cases hm : composedCtl.move c.mode with
  | stop report => simp only [stepRows, hm, List.not_mem_nil] at h
  | cont a =>
    simp only [stepRows, hm] at h
    obtain ⟨⟨reply,t⟩, row, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨a, rfl, ((rowCorrespondence r).1 _ _ _ _).mp row, rfl⟩

private def nextWith (r : Bool) (c : Cut) (o : Obs) : List Cut :=
  (stepRows r c).filterMap fun (reply,d) => if reply = o then some d else none

private def follow (r : Bool) : List Obs → Cut → List Cut
  | [], c => [c]
  | o :: os, c => (nextWith r c o).flatMap (follow r os)

private theorem followSound {r : Bool} {word : List Obs} {c d : Cut}
    (atEnd : d ∈ follow r word c) :
    ObsPath (composedSource r) composedCtl word c.state c.mode d.state d.mode := by
  induction word generalizing c with
  | nil =>
    have eq : d = c := List.mem_singleton.mp atEnd
    subst d
    exact .here _ _
  | cons o os ih =>
    change d ∈ (nextWith r c o).flatMap (follow r os) at atEnd
    obtain ⟨u, step, tail⟩ := List.mem_flatMap.mp atEnd
    unfold nextWith at step
    obtain ⟨⟨reply,t⟩, row, eq⟩ := List.mem_filterMap.mp step
    change (if reply = o then some t else none) = some u at eq
    split at eq
    · rename_i same
      have endpoint := Option.some.inj eq
      subst t
      subst reply
      obtain ⟨a, move, edge, mem⟩ := rowSound row
      have rest := ih tail
      rw [mem] at rest
      exact .next move edge rest
    · cases eq

private def cutRank (c : Cut) : Nat := rank ((c.state.1,c.state.2.1),c.mode.1)
private def plant (c : Cut) : List Bool := [c.state.1,c.state.2.1,c.state.2.2]
private def memories (c : Cut) : List Bool := [c.mode.1,c.mode.2.1]
private def offer (c : Cut) : String :=
  match composedCtl.move c.mode with
  | .cont (.inr _) => "right"
  | .cont (.inl _) => "left"
  | .stop .done => "stop"
private def truthfulStop (c : Cut) : Bool :=
  match composedCtl.move c.mode with
  | .stop .done => c.state.2.1
  | .cont _ => false

private def stablePeer := follow false [peer] initial
private def stableFinish := follow false [peer,finish] initial
private def weakPeer := follow true [peer] initial
private def weakPrepare := follow true [peer,prepare] initial
private def restored := follow true [peer,prepare,peer] initial
private def weakDefer := follow true [peer,prepare,rightDefer] initial

private theorem stableCuts :
    stablePeer = [reducedCut] ∧ stableFinish = [finalCut] ∧
    (composedSource false).terminal finalCut.state .done ∧
    composedCtl.move finalCut.mode = .stop .done ∧
    ObsPath (composedSource false) composedCtl [peer,finish]
      initial.state initial.mode finalCut.state finalCut.mode := by
  exact ⟨by decide, by decide, composed_rank_witness.2.2.2.2.2,
    composed_rank_witness.2.2.2.2.1, composed_rank_witness.2.2.2.1⟩

private theorem unaddressedWitness :
    ObsPath (source false) ctl [peer] start false reduced false ∧
    ObsPath (source false) ctl [peer,finish] start false finished true :=
  ⟨reachable_rank_change.1, reachable_rank_change.2.2.2.2.1⟩

private def narrow (g : Bool) : List Bool := [g]
private def wide (g : Bool) : List Bool := rely g ++ [true]
private def localCheck (targets : Bool → List Bool) : Bool :=
  certifyLocalObligation left localCtl localCert targets Prod.snd supplyLocal rank

private def ownSafeLeft : Bool := certifyLocalSafe left localCtl localCert rely
private def ownSafeRight : Bool := certifyLocalSafe (right false) peerCtl peerCells rely

private theorem localChecks :
    localCheck rely = true ∧ localCheck narrow = true ∧ localCheck wide = false ∧
    ownSafeLeft = true ∧ ownSafeRight = true :=
  ⟨shared_local_certificate, by decide, by decide, by decide, by decide⟩

-- Apply both certificates on the reached peer and left delivery cuts, and
-- apply the rank law to the preparation row even though stable scheduling
-- never presents that row at gate=true.
private theorem preserved :
    ((false,false),false) ∈ localCert ∧ ((false,true),true) ∈ peerCells ∧
    ((false,true),true) ∈ localCert ∧ ((false,true),true) ∈ peerCells ∧
    rank ((false,false),false) < rank ((true,false),false) ∧
    rank ((false,true),true) < rank ((false,false),false) ∧
    rank ((false,false),false) ≤ rank ((true,false),false) := by
  have peerStep : (enumerated (right false)).step (true,false) .awaitService true (false,true) :=
    List.Mem.tail _ List.mem_cons_self
  have finishStep : (enumerated left).step (false,false) .awaitService .finished (false,true) :=
    List.Mem.tail _ List.mem_cons_self
  have prepStep : (enumerated left).step (true,false) .awaitService .prepared (false,false) :=
    List.Mem.tail _ List.mem_cons_self
  have l := safeLeft.stable true false false false (by decide) (List.Mem.tail _ List.mem_cons_self)
  have r := (safeRight.step_closed true false false true false true (by decide) peerStep).1
  exact ⟨l, r, (safeLeft.step_closed false false false .finished false true l finishStep).1,
    safeRight.stable false true true false r List.mem_cons_self,
    shared_local_sound.own_supplied true false false .prepared false false
      (by decide) Bool.false_ne_true prepStep rfl,
    shared_local_sound.own_supplied false false false .finished false true
      l Bool.false_ne_true finishStep rfl,
    shared_local_sound.other true false false false (by decide) Bool.false_ne_true (by decide)⟩

private def admitted (targets : Bool → List Bool) (s t : Cut) : Bool :=
  decide (t.state.1 ∈ targets s.state.1)

private def forPairs (xs ys : List Cut) (f : Cut → Cut → α) : List α :=
  xs.flatMap fun x => ys.map (f x)

private theorem relyCuts :
    stablePeer.any (admitted rely initial) = true ∧
    stablePeer.any (admitted narrow initial) = false ∧
    (forPairs weakPrepare restored (admitted rely)).any id = false ∧
    (weakPrepare ++ restored).map cutRank = [1,2] := by decide

private def localCertObs : FindingValue := FindingValue.obj [
  ("checkerAccepted", FindingValue.encode (localCheck rely)), ("narrowCheckerAccepted", FindingValue.encode (localCheck narrow)),
  ("restoringCheckerAccepted", FindingValue.encode (localCheck wide)),
  ("safeLeft", FindingValue.encode ownSafeLeft), ("safeRight", FindingValue.encode ownSafeRight),
  ("peerCovered", FindingValue.encode (stablePeer.any (admitted rely initial))),
  ("narrowPeerCovered", FindingValue.encode (stablePeer.any (admitted narrow initial))),
  ("restoringPeerCovered", FindingValue.encode ((forPairs weakPrepare restored (admitted rely)).any id)),
  ("restorationRanks", FindingValue.encode ((weakPrepare ++ restored).map cutRank)),
  ("leftDrops", FindingValue.encode (forPairs weakPeer weakPrepare (fun x y => decide (cutRank y < cutRank x)) ++
    forPairs stablePeer stableFinish (fun x y => decide (cutRank y < cutRank x))))]

private def peerDropObs : FindingValue :=
  let cuts := initial :: (stablePeer ++ stableFinish)
  FindingValue.obj [ ("states", FindingValue.encode (cuts.map plant)), ("localMemories", FindingValue.encode (cuts.map memories)),
    ("offers", FindingValue.encode (cuts.map offer)), ("ranks", FindingValue.encode (cuts.map cutRank)),
    ("supplies", FindingValue.encode (cuts.map Cut.supplies)), ("truthfulStop", FindingValue.encode (stableFinish.any truthfulStop)) ]

private def visitStable : Nat → Cut → List Cut
  | 0, c => [c]
  | n + 1, c => c :: (stepRows false c).flatMap (fun (_,d) => visitStable n d)

private def closed (cs : List Cut) : Bool :=
  cs.all fun c => (stepRows false c).all fun (_,d) => decide (d ∈ cs)

-- Two steps already give closed sets in this projection; the typed bound
-- below is not limited to two observations and allows arbitrary deferrals.
private theorem stableClosed :
    closed (visitStable 2 initial) = true ∧ closed (visitStable 2 reducedCut) = true := by decide

private def avoid (s : State) : Prop := s.2.1 ≠ true
private theorem stableBound :
    (∀ t q, ¬ SupplyPath (composedSource false) composedCtl composedSupply avoid 2 start atStart t q) ∧
    (∀ t q, ¬ SupplyPath (composedSource false) composedCtl composedSupply avoid 1 reduced atReduced t q) :=
  ⟨fun _ _ => shared_discharge_bound (by decide) (by decide),
    fun _ _ => shared_discharge_bound (by decide) (by decide)⟩

private def pendingCounts (c : Cut) : List Nat :=
  ((visitStable 2 c).filter fun d => !d.state.2.1).map (fun d => d.supplies - c.supplies)

private def boundObs : FindingValue :=
  let cuts := [initial, reducedCut]
  let finishedCuts := [(initial,stableFinish), (reducedCut,follow false [finish] reducedCut)]
  FindingValue.obj [ ("initialRanks", FindingValue.encode (cuts.map cutRank)),
    ("pendingMax", FindingValue.encode (cuts.map fun c => (pendingCounts c).foldl Nat.max 0)),
    ("boundHolds", FindingValue.encode (cuts.map fun c => (pendingCounts c).all fun n => decide (n < cutRank c))),
    ("finalSupplies", FindingValue.encode (finishedCuts.flatMap fun (c,ends) => ends.map (fun d => d.supplies - c.supplies))) ]

private def repeatWord (k : Nat) : List Obs := peer :: (List.replicate k [prepare,peer]).flatten
private def prefixKs : List Nat := [0, 1, 2, 8]
private def restoringCuts : List Cut := prefixKs.flatMap fun k => follow true (repeatWord k) initial
private def restoredCut (k : Nat) (bit : Bool) : Cut := ⟨(true,false,bit),(false,true,some false),k⟩

private theorem restoringWords :
    restoringCuts = [restoredCut 0 true, restoredCut 1 false, restoredCut 2 true, restoredCut 8 true] ∧
    prefixKs.map (fun k => (follow false (repeatWord k) initial).any (fun c => !c.state.2.1)) =
      [true, false, false, false] := by decide

private theorem eightCyclePath :
    ObsPath (composedSource true) composedCtl (repeatWord 8) start atStart
      (true,false,true) (false,true,some false) :=
  followSound (show restoredCut 8 true ∈ follow true (repeatWord 8) initial by decide)

private def defeats (k : Nat) : Prop :=
  ∃ bit q, SupplyPath (composedSource true) composedCtl composedSupply avoid k start atStart (true,false,bit) q

private theorem restoringCounterexamples : defeats 0 ∧ defeats 1 ∧ defeats 2 ∧ defeats 8 :=
  ⟨restoring_rely_defeats_bound 0, restoring_rely_defeats_bound 1,
    restoring_rely_defeats_bound 2, restoring_rely_defeats_bound 8⟩

private def restoringObs : FindingValue := FindingValue.obj [
  ("supplied", FindingValue.encode (restoringCuts.map Cut.supplies)), ("ranks", FindingValue.encode (restoringCuts.map cutRank)),
  ("pending", FindingValue.encode (restoringCuts.map fun c => !c.state.2.1)),
  ("peerBits", FindingValue.encode (restoringCuts.map fun c => c.state.2.2)),
  ("stablePending", FindingValue.encode (prefixKs.map fun k => (follow false (repeatWord k) initial).any (fun c => !c.state.2.1))),
  ("stableOverBound", FindingValue.encode ((pendingCounts initial).any fun n => decide (cutRank initial ≤ n))) ]

private def deferrals : List (Cut × List Obs) :=
  [(initial, List.replicate 8 rightDefer), (reducedCut, List.replicate 8 leftDefer)]

private theorem deferPaths (n : Nat) :
    ObsPath (composedSource false) composedCtl (List.replicate n rightDefer) start atStart start atStart ∧
    ObsPath (composedSource false) composedCtl (List.replicate n leftDefer) reduced atReduced reduced atReduced ∧
    SupplyPath (composedSource false) composedCtl composedSupply avoid 0 start atStart start atStart ∧
    SupplyPath (composedSource false) composedCtl composedSupply avoid 0 reduced atReduced reduced atReduced := by
  induction n with
  | zero => exact ⟨.here .., .here .., .here Bool.false_ne_true, .here Bool.false_ne_true⟩
  | succ n ih =>
    simp only [List.replicate_succ]
    refine ⟨.next rfl ⟨List.mem_cons_self,rfl⟩ ih.1,
      .next rfl ⟨List.mem_cons_self,rfl⟩ ih.2.1, ?_, ?_⟩
    · exact .unsupplied (a := .inr .awaitService) (o := rightDefer) (t := start)
        Bool.false_ne_true rfl ⟨List.mem_cons_self,rfl⟩ id ih.2.2.1
    · exact .unsupplied (a := .inl .awaitService) (o := leftDefer) (t := reduced)
        Bool.false_ne_true rfl ⟨List.mem_cons_self,rfl⟩ Bool.false_ne_true ih.2.2.2

private theorem definiteDeferrals :
    follow false (List.replicate 8 rightDefer) initial = [initial] ∧
    follow false (List.replicate 8 leftDefer) reducedCut = [reducedCut] ∧
    composedSupply reduced (.inl .awaitService) finish finished :=
  ⟨by decide, by decide, rfl⟩

private def offerObs : FindingValue :=
  let reached := deferrals.flatMap fun (c,w) => (follow false w c).map fun d => (c,w.length,d)
  FindingValue.obj [ ("offers", FindingValue.encode (deferrals.map fun (c,_) => offer c)),
    ("deferrals", FindingValue.encode (reached.map fun (_,n,_) => n)),
    ("unchanged", FindingValue.encode (reached.map fun (c,_,d) => decide (c = d))),
    ("supplies", FindingValue.encode (reached.map fun (_,_,d) => d.supplies)),
    ("positiveSupplies", FindingValue.encode ((stableFinish.map Cut.supplies).foldl Nat.add 0)),
    ("rightDeferralMemory", FindingValue.encode ((weakPrepare ++ weakDefer).map fun c => c.mode.2.1)) ]

def cases : List (String × FindingValue) := [
  ("m3-local-cert", localCertObs),
  ("m3-peer-rank-drop", peerDropObs),
  ("m3-supply-bound", boundObs),
  ("m3-restoring-rely", restoringObs),
  ("m3-offer-not-supply", offerObs)]

end Core3FindingM3
