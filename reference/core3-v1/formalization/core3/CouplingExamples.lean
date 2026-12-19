import ProbGameMap
import ProbabilityExamples

namespace SourceOracle.CouplingExamples
open Core3 (Coupling Dist Moore NNQ wsum)

/-- Merge adjacent occurrences, leaving the rest of the weighted sum untouched. -/
theorem merge_expect (f : X → NNQ) (x : X) (w v u : NNQ) (xs : List (X × NNQ))
    (mass : NNQ.Eq (w.add v) u) :
    NNQ.Eq (wsum ((x,w)::(x,v)::xs) f) (wsum ((x,u)::xs) f) := by
  have head : NNQ.Eq ((w.mul (f x)).add (v.mul (f x))) (u.mul (f x)) :=
    NNQ.eq_trans (NNQ.add_congr (NNQ.mul_comm ..) (NNQ.mul_comm ..))
      (NNQ.eq_trans (NNQ.eq_symm (NNQ.mul_add ..))
        (NNQ.eq_trans (NNQ.mul_comm ..) (NNQ.mul_congr mass (NNQ.eq_refl _))))
  exact NNQ.eq_trans (NNQ.eq_symm (NNQ.add_assoc ..)) (NNQ.add_congr head (NNQ.eq_refl _))

theorem merge_support (x : X) (w v u : NNQ) (xs : List (X × NNQ)) (y : X)
    (hw : 0 < w.num) (hv : 0 < v.num) (hu : 0 < u.num) :
    y ∈ Dist.positive ((x,w)::(x,v)::xs) ↔ y ∈ Dist.positive ((x,u)::xs) := by
  simp only [Dist.positive_cons, hw, hv, hu, and_true, ← or_assoc, or_self]

namespace Quotient

inductive State where
  | start | accepted | rejected
  deriving DecidableEq

abbrev Split := State × Bool

private def half : NNQ := ⟨1,2,by decide⟩
private def quarter : NNQ := ⟨1,4,by decide⟩

private def coarseDist : Dist (Bool × State) :=
  ⟨[((true,.accepted),half), ((false,.rejected),half)], by decide⟩

private def splitDist : Dist (Bool × Split) :=
  ⟨[((true,(.accepted,false)),quarter), ((true,(.accepted,true)),quarter),
    ((false,(.rejected,false)),half)], by decide⟩

private def splitJoint : Dist ((Bool × State) × (Bool × Split)) :=
  splitDist.map fun (o,t) => ((o,t.1),(o,t))

/-- The joint couples one coarse positive atom to two distinct fine positive atoms. -/
def splitCoupling : Coupling (fun p q => p.1 = q.1 ∧ q.2.1 = p.2) coarseDist splitDist where
  joint := splitJoint
  supp := by
    intro z hz
    obtain ⟨⟨o,t⟩,_,rfl⟩ := Dist.mem_support_map.mp hz
    exact ⟨rfl,rfl⟩
  left_marg := by
    constructor
    · intro f
      exact merge_expect f (true,State.accepted) quarter quarter half [((false,.rejected),half)] (by decide)
    · intro y
      exact merge_support (true,State.accepted) quarter quarter half [((false,.rejected),half)] y
        (by decide) (by decide) (by decide)
  right_marg := by rw [splitJoint, Dist.map_map, Dist.map_id]; exact Dist.Same.refl _

private def coarse : SegalaEnum State Unit Bool Unit where
  branches s _ := if decide (s = .start) then [coarseDist] else []
  permitted s _ := decide (s = .start)
  terminal s _ := decide (s = .accepted)

private def fine : SegalaEnum Split Unit Bool Unit where
  branches t _ := if decide (t.1 = .start) then [splitDist] else []
  permitted t _ := coarse.permitted t.1 ()
  terminal t _ := coarse.terminal t.1 ()

def quotientToSplit : ProbGameMap coarse fine where
  R s t := t.1 = s
  send := id
  read _ := id
  mapDiag := id
  terminal := by rintro s t ⟨⟩ rfl ht; exact ht
  ready := by
    rintro s t ⟨⟩ rfl hp _
    change decide (t.1 = State.start) = true at hp
    refine ⟨hp, ?_⟩
    simp only [fine, hp, ↓reduceIte]
    exact List.cons_ne_nil _ _
  back := by
    rintro s t ⟨⟩ rfl hp _ d hd
    change decide (t.1 = State.start) = true at hp
    simp only [coarse, fine, hp, ↓reduceIte, List.mem_singleton] at hd ⊢
    subst d
    exact ⟨coarseDist,rfl,⟨splitCoupling⟩⟩

def splitToQuotient : ProbGameMap fine coarse where
  R t s := t.1 = s
  send := id
  read _ := id
  mapDiag := id
  terminal := by rintro t s ⟨⟩ rfl ht; exact ht
  ready := by
    rintro t s ⟨⟩ rfl hp _
    change decide (t.1 = State.start) = true at hp
    refine ⟨hp, ?_⟩
    simp only [coarse, hp, ↓reduceIte]
    exact List.cons_ne_nil _ _
  back := by
    rintro t s ⟨⟩ rfl hp _ d hd
    change decide (t.1 = State.start) = true at hp
    simp only [coarse, fine, hp, ↓reduceIte, List.mem_singleton] at hd ⊢
    subst d
    exact ⟨splitDist,rfl,⟨{
      joint := splitCoupling.symm.joint
      supp := fun z hz => let h := splitCoupling.symm.supp z hz; ⟨h.1.symm,h.2⟩
      left_marg := splitCoupling.symm.left_marg
      right_marg := splitCoupling.symm.right_marg }⟩⟩

/-- Exact transport for all horizons and all controllers on the original `M`. -/
theorem quotient_payoff_eq (payoff : Unit → NNQ) (ctl : Moore (Action Unit Unit) Bool M)
    (k : Nat) (t : Split) (m : M) :
    NNQ.Eq (probReachesPayoff payoff coarse ctl k t.1 m) (probReachesPayoff payoff fine ctl k t m) := by
  have u := probGameMap_le quotientToSplit payoff payoff (fun _ => NNQ.le_refl _) ctl k (t := t) rfl m
  have v := probGameMap_le splitToQuotient payoff payoff (fun _ => NNQ.le_refl _) ctl k (s := t) rfl m
  rw [probReachesPayoff_identityLens (f := quotientToSplit) ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩] at u
  rw [probReachesPayoff_identityLens (f := splitToQuotient) ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩] at v
  exact NNQ.eq_of_le_of_le u v

private def ctl : Moore (Action Unit Unit) Bool Bool :=
  ⟨fun done => if done then .stop () else .cont (),fun _ _ => true⟩

theorem quotient_stop_half :
    NNQ.Eq (probReachesStop coarse ctl 1 .start false) half ∧
      NNQ.Eq (probReachesStop fine ctl 1 (.start,false) false) half :=
  ⟨by decide, NNQ.eq_trans (NNQ.eq_symm (quotient_payoff_eq (fun _ => NNQ.one) ctl 1 (.start,false) false)) (by decide)⟩

end Quotient
end SourceOracle.CouplingExamples

namespace SourceOracle.Synthesis.Terminal.Examples
open Core3 (Coupling Dist NNQ wsum)
open SourceOracle.CouplingExamples (merge_expect merge_support)

inductive EscalationRel : State → State → Prop where
  | diagonal (s : State) : EscalationRel s s
  | improved : EscalationRel .failedHandoff .escalated

private def tenth (n : Nat) : NNQ := ⟨n,10,by decide⟩
private def esc : Observation × State := (.handoff,.escalated)
private def fail : Observation × State := (.handoff,.failedHandoff)

private def escalationJoint : Dist ((Observation × State) × (Observation × State)) :=
  ⟨[((esc,esc),tenth 1), ((fail,esc),tenth 8), ((fail,fail),tenth 1)], by decide⟩

private def EscOutcome (x y : Observation × State) : Prop := x.1 = y.1 ∧ EscalationRel x.2 y.2

def escalationCoupling : Coupling EscOutcome (escalationDist false) (escalationDist true) where
  joint := escalationJoint
  supp := by
    intro z hz
    change z ∈ [(esc,esc),(fail,esc),(fail,fail)] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨rfl,.diagonal _⟩
    · exact ⟨rfl,.improved⟩
    · exact ⟨rfl,.diagonal _⟩
  left_marg := by
    constructor
    · intro f
      exact NNQ.add_congr (NNQ.eq_refl _) (merge_expect f fail (tenth 8) (tenth 1) (tenth 9) [] (by decide))
    · intro y
      change y ∈ Dist.positive ((esc,tenth 1)::(fail,tenth 8)::(fail,tenth 1)::[]) ↔
        y ∈ Dist.positive ((esc,tenth 1)::(fail,tenth 9)::[])
      simp only [Dist.positive_cons esc, merge_support fail (tenth 8) (tenth 1) (tenth 9) [] y
        (by decide) (by decide) (by decide)]
  right_marg := ⟨fun f => merge_expect f esc (tenth 1) (tenth 8) (tenth 9) [(fail,tenth 1)] (by decide),
    fun y => merge_support esc (tenth 1) (tenth 8) (tenth 9) [(fail,tenth 1)] y (by decide) (by decide) (by decide)⟩

private def diagonalCoupling (d : Dist (Observation × State)) : Coupling EscOutcome d d where
  joint := (Coupling.refl d).joint
  supp := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := Dist.mem_support_map.mp hz
    exact ⟨rfl,.diagonal _⟩
  left_marg := (Coupling.refl d).left_marg
  right_marg := (Coupling.refl d).right_marg

/-- Low reliability refines to high reliability using failed-to-successful pairing. -/
def escalationLowHigh : ProbGameMap (escalationKernel false) (escalationKernel true) where
  R := EscalationRel
  send := id
  read _ := id
  mapDiag := id
  terminal := by
    intro s t d h ht
    cases h with
    | diagonal => exact ht
    | improved => cases d <;> cases ht
  ready := by
    intro s t a h hp hn
    cases h with
    | diagonal s =>
      refine ⟨hp,?_⟩
      cases s <;> cases a <;> first | exact hn | decide
    | improved => cases a <;> cases hp
  back := by
    intro s t a h hp hn d hd
    cases h with
    | diagonal s =>
      cases s <;> cases a <;>
        first
        | exact ⟨d,hd,⟨diagonalCoupling d⟩⟩
        | have he : d = escalationDist true := List.mem_singleton.mp hd
          subst d
          exact ⟨escalationDist false,List.mem_cons_self,⟨escalationCoupling⟩⟩
    | improved => cases a <;> cases hp

theorem escalation_low_high_pointed : escalationLowHigh.R .committed .committed ∧
    escalationLowHigh.IdentityLens := ⟨.diagonal _,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem escalation_low_high_payoff :
    probReachesStop (escalationKernel false) escalationCtl 1 .committed false ≤
      probReachesStop (escalationKernel true) escalationCtl 1 .committed false := by
  have h := probGameMap_le escalationLowHigh (fun _ => NNQ.one) (fun _ => NNQ.one)
    (fun _ => NNQ.le_refl _) escalationCtl 1 escalation_low_high_pointed.1 false
  rw [probReachesPayoff_identityLens escalation_low_high_pointed.2] at h
  exact h

/-- Even with equal support, no pointed map refines in the reverse direction. -/
theorem no_escalation_high_low :
    ¬ ∃ f : ProbGameMap (escalationKernel true) (escalationKernel false),
      f.R .committed .committed := by
  rintro ⟨f,rel⟩
  have ready := (f.ready (a := .escalate) rel rfl (by decide)).1
  have send : f.send .escalate = .escalate := by
    cases h : f.send .escalate with
    | attempt => rw [h] at ready; cases ready
    | escalate => rfl
  have le := probGameMap_le f (fun _ => NNQ.one) (fun _ => NNQ.one)
    (fun _ => NNQ.le_refl _) escalationCtl 1 rel false
  have upper : probReachesStop (escalationKernel false) (escalationCtl.mapActionLens f)
      1 .committed false ≤ tenth 1 := by
    unfold probReachesStop
    simp only [probReachesPayoff, Core3.Moore.mapActionLens, escalationCtl, Bool.false_eq_true,
      ite_false, send, ite_true]
    generalize f.mapDiag .escalated = d
    cases d <;> decide
  exact (by decide : ¬ tenth 9 ≤ tenth 1)
    (NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm escalation_threshold.1)) (NNQ.le_trans le upper))

end SourceOracle.Synthesis.Terminal.Examples
