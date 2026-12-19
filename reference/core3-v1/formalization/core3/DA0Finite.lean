import DA0
import Synthesis
import Mathlib.Data.List.Nodup

namespace Core3.DA0
open SourceOracle Synthesis

private def grow (x : Int) : List Int := [x-3,x-1,x+1,x+3]

/-- Score envelope for starts with score either −2 or 0. The index counts
completions since that cut, not all raw requests. Both seeds are intentional. -/
def da0Scores : Nat → List Int
  | 0 => [-2,0]
  | n+1 => ((da0Scores n).flatMap grow).dedup

private theorem scores_nodup (n : Nat) : (da0Scores n).Nodup := by
  cases n with
  | zero => decide
  | succ n => exact List.nodup_dedup _

private theorem grow_score {n x} (h : x ∈ da0Scores n) (p y : Bool) :
    x + scoreDelta p y ∈ da0Scores (n+1) := by
  apply mem_dedup_decidable.mpr
  apply List.mem_flatMap.mpr
  refine ⟨x,h,?_⟩
  cases p <;> cases y <;> simp [grow, scoreDelta, Int.sub_eq_add_neg, show (1 : Int) + 2 = 3 from rfl,
    show (1 : Int) + -2 = -1 from rfl, show (-1 : Int) + 2 = 1 from rfl,
    show (-1 : Int) + -2 = -3 from rfl]

private def slots : Nat → List (Option Bool)
  | 0 => [none]
  | _+1 => [none,some false,some true]

private theorem slots_nodup (k : Nat) : (slots k).Nodup := by
  cases k with
  | zero => decide
  | succ k => change ([none,some false,some true] : List (Option Bool)).Nodup; decide

private theorem mem_slots (s : DA0State) : s.slot ∈ slots s.budget ↔ pendingSafe s := by
  obtain ⟨x,q,k⟩ := s
  cases k with
  | zero => simp [slots,pendingSafe]
  | succ k =>
    cases q with
    | none => simp [slots,pendingSafe]
    | some q => cases q <;> simp [slots,pendingSafe]

private def atBudget (H k : Nat) : List DA0State :=
  (da0Scores (H-k)).flatMap fun x => (slots k).map fun slot => ⟨x,slot,k⟩

def da0States (H : Nat) : List DA0State :=
  (List.range (H+1)).flatMap (atBudget H)

theorem mem_da0States {H s} : s ∈ da0States H ↔
    pendingSafe s ∧ ∃ n, n + s.budget = H ∧ s.score ∈ da0Scores n := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨slot,hs,rfl⟩ := List.mem_map.mp h
    exact ⟨(mem_slots _).mp hs,H-k,Nat.sub_add_cancel (Nat.lt_succ_iff.mp (List.mem_range.mp hk)),hx⟩
  · rintro ⟨hs,n,hn,hx⟩
    have hk : s.budget ≤ H := Nat.le.intro ((Nat.add_comm ..).trans hn)
    have eq : H - s.budget = n := Nat.sub_eq_of_eq_add hn.symm
    refine List.mem_flatMap.mpr ⟨s.budget,List.mem_range.mpr (Nat.lt_succ_iff.mpr hk),?_⟩
    exact List.mem_flatMap.mpr ⟨s.score,eq.symm ▸ hx,
      List.mem_map.mpr ⟨s.slot,(mem_slots s).mpr hs,by cases s; rfl⟩⟩

private theorem mem_atBudget_budget {H k s} (h : s ∈ atBudget H k) : s.budget = k := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ]
    exact List.pairwise_append.mpr ⟨ih, by simp, fun x hx y hy eq => by
      obtain rfl := List.mem_singleton.mp hy
      exact Nat.ne_of_lt (List.mem_range.mp hx) eq⟩

theorem da0States_nodup (H : Nat) : (da0States H).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun k _ => ?_, (range_nodup _).imp ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => List.pairwise_map.mpr ((slots_nodup k).imp (fun h eq => h (congrArg DA0State.slot eq))),
      (scores_nodup (H-k)).imp ?_⟩
    intro x z diff s hx hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,_,he⟩ := List.mem_map.mp hz
    exact diff (congrArg DA0State.score he).symm
  · intro k l diff s hk hl
    exact diff ((mem_atBudget_budget hk).symm.trans (mem_atBudget_budget hl))

private theorem step_score_budget {s a o t} (step : da0Step s a o t) :
    (t.score = s.score ∧ t.budget = s.budget) ∨
      (t.budget + 1 = s.budget ∧ ∃ p y, t.score = s.score + scoreDelta p y) := by
  cases step <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,_,_,rfl⟩

theorem da0Step_closed {H s a o t} (hs : s ∈ da0States H) (edge : da0Step s a o t) :
    t ∈ da0States H := by
  obtain ⟨valid,n,hn,hx⟩ := mem_da0States.mp hs
  apply mem_da0States.mpr ⟨pendingSafe_step valid edge,?_⟩
  rcases step_score_budget edge with ⟨sc,b⟩ | ⟨b,p,y,sc⟩
  · exact ⟨n,b.symm ▸ hn,sc.symm ▸ hx⟩
  · refine ⟨n+1,?_ ,sc.symm ▸ grow_score hx p y⟩
    calc n + 1 + t.budget = n + (t.budget + 1) := by rw [Nat.add_right_comm,Nat.add_assoc]
      _ = H := b.symm ▸ hn

theorem da0Closed (H : Nat) (cmds : List DA0Cmd) :
    ClosedStates da0Enum.toEnumeration (da0States H) cmds := by
  intro s hs a _ p hp
  exact da0Step_closed hs ((da0Corresponds.1.1 s a p.1 p.2).mp hp)

theorem da0_seed_mem (H : Nat) (slot : Option Bool) (x : Int) (seed : x = -2 ∨ x = 0)
    (valid : pendingSafe ⟨x,slot,H⟩) : (⟨x,slot,H⟩ : DA0State) ∈ da0States H := by
  exact mem_da0States.mpr ⟨valid,0,Nat.zero_add _,by simpa only [da0Scores,List.mem_cons,List.not_mem_nil,or_false] using seed⟩

end Core3.DA0
