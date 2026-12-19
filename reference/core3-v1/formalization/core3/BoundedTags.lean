import ProgressSynthesize

namespace SourceOracle.Contracts.BoundedTags
open Synthesis Synthesis.Terminal

/-- Logical generations are not inputs to this computation. Both operands
are residues; the positive modulus is a fixed interface parameter. -/
def decodedAge (M curTag reqTag : Nat) : Nat := (curTag + M - reqTag) % M

theorem decodedAge_sum {M req age : Nat} (hr : req < M) (ha : age < M) :
    decodedAge M ((req + age) % M) req = age := by
  have rotate : req + age + M - req = age + M := by
    rw [Nat.add_assoc, Nat.add_comm req, Nat.add_sub_cancel]
  unfold decodedAge
  by_cases h : req + age < M
  · rw [Nat.mod_eq_of_lt h, rotate, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have le := Nat.le_of_not_gt h
    have small : req + age - M < M := by
      simpa only [Nat.add_sub_cancel] using Nat.sub_lt_sub_right le (Nat.add_lt_add hr ha)
    rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt small, Nat.sub_add_cancel le,
      Nat.add_comm req age, Nat.add_sub_cancel, Nat.mod_eq_of_lt ha]

theorem decodedAge_eq {M n g : Nat} (hg : g < n) (ha : n - 1 - g < M) :
    decodedAge M ((n - 1) % M) (g % M) = n - 1 - g := by
  have sum : g + (n - 1 - g) = n - 1 := Nat.add_comm .. ▸
    Nat.sub_add_cancel (Nat.le_sub_one_of_lt hg)
  have residues : (g % M + (n - 1 - g)) % M = (n - 1) % M := by
    rw [Nat.mod_add_mod, sum]
  rw [← residues]
  exact decodedAge_sum (Nat.mod_lt _ (Nat.zero_lt_of_lt ha)) ha

theorem exact_routing {M H D n g : Nat} (bound : H + D ≤ M) (hg : g < n)
    (within : n - 1 - g < H + D) :
    (decodedAge M ((n - 1) % M) (g % M) < H ↔ n - 1 - g < H) ∧
    (H ≤ decodedAge M ((n - 1) % M) (g % M) ↔ H ≤ n - 1 - g) := by
  rw [decodedAge_eq hg (within.trans_le bound)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem wraparound_collision {M n : Nat} (past : M ≤ n - 1) :
    (n - 1 - M) % M = (n - 1) % M := (Nat.mod_eq_sub_mod past).symm

/-- No Boolean tag classifier can separate newest from age `M`. This
applies to unbounded staleness as well as `H ≤ M < H + D`. -/
theorem no_stale_classifier {M n : Nat} (past : M ≤ n - 1)
    (classify : Nat → Nat → Bool) :
    ¬ (classify ((n - 1) % M) ((n - 1) % M) = true ∧
       classify ((n - 1) % M) ((n - 1 - M) % M) = false) := by
  rw [wraparound_collision past]
  exact fun ⟨yes,no⟩ => Bool.noConfusion (yes.symm.trans no)

theorem no_exact_live_slot {M n : Nat} (pos : 0 < M) (past : M ≤ n - 1)
    (route : Nat → Nat → Option Nat) :
    ¬ (route ((n - 1) % M) ((n - 1) % M) = some 0 ∧
       route ((n - 1) % M) ((n - 1 - M) % M) = some M) := by
  rw [wraparound_collision past]
  exact fun ⟨a,b⟩ => (Nat.ne_of_lt pos) (Option.some.inj (a.symm.trans b))

/-- The required output is a live relative slot, or rejection. The quantifier
ranges over epochs in which the full live window has been introduced. -/
def Exact (H D M : Nat) (route : Nat → Nat → Option Nat) : Prop :=
  ∀ n g, H ≤ n → g < n → n - 1 - g < H + D →
    route ((n - 1) % M) (g % M) = if n - 1 - g < H then some (n - 1 - g) else none

def route (H M cur req : Nat) : Option Nat :=
  let age := decodedAge M cur req
  if age < H then some age else none

theorem threshold {H D M : Nat} (live : 0 < H) (pos : 0 < M) :
    (∃ f, Exact H D M f) ↔ H + D ≤ M := by
  constructor
  · rintro ⟨f, hf⟩
    apply Nat.le_of_not_gt
    intro small
    let n := (H + M) + 1
    have epoch : H ≤ n := (Nat.le_add_right ..).trans (Nat.le_succ _)
    have past : M ≤ n - 1 := Nat.le_add_left ..
    have newest : n - 1 < n := Nat.lt_succ_self _
    have older : n - 1 - M < n := (Nat.sub_le ..).trans_lt newest
    have age0 : n - 1 - (n - 1) = 0 := Nat.sub_self _
    have ageM : n - 1 - (n - 1 - M) = M := Nat.sub_sub_self past
    have a := hf n (n - 1) epoch newest (age0.symm ▸ live.trans_le (Nat.le_add_right H D))
    have b := hf n (n - 1 - M) epoch older (ageM.symm ▸ small)
    rw [age0, ite_eq_left live] at a
    rw [ageM] at b
    by_cases inWindow : M < H
    · exact no_exact_live_slot pos past f ⟨a, by rwa [ite_eq_left inWindow] at b⟩
    · exact no_stale_classifier past (fun c r => (f c r).isSome)
        ⟨by rw [a]; rfl, by rw [b, ite_eq_right inWindow]; rfl⟩
  · intro h
    exact ⟨route H M, fun _ _ _ hg age => by rw [route, decodedAge_eq hg (age.trans_le h)]⟩

inductive Command (M : Nat) where
  | advance | check (req : Fin M)
  deriving DecidableEq, Repr

inductive Obs where
  | advanced | routed (slot : Option Nat)
  deriving DecidableEq, Repr

abbrev Diagnosis (M : Nat) := Fin M × Option Nat

/-- Finite interface truth: the observation is the canonical residue solving
`req + age ≡ cur`. Logical-age truth additionally needs the environment bound. -/
def Routes (H : Nat) (cur req : Fin M) (slot : Option Nat) : Prop :=
  ∃ age, age < M ∧ (req.val + age) % M = cur.val ∧
    slot = (if age < H then some age else none)

theorem routes_iff (H : Nat) (cur req : Fin M) (slot : Option Nat) :
    route H M cur.val req.val = slot ↔ Routes H cur req slot := by
  constructor
  · intro h
    have reqLe : req.val ≤ cur.val + M := req.isLt.le.trans (Nat.le_add_left ..)
    refine ⟨decodedAge M cur.val req.val, Nat.mod_lt _ (Nat.zero_lt_of_lt cur.isLt),?_,h.symm⟩
    rw [decodedAge, Nat.add_mod_mod, Nat.add_comm req.val, Nat.sub_add_cancel reqLe,
      Nat.add_mod_right, Nat.mod_eq_of_lt cur.isLt]
  · rintro ⟨age,ha,he,rfl⟩
    rw [route, ← he, decodedAge_sum req.isLt ha]

private def next (cur : Fin M) : Fin M :=
  ⟨(cur.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt cur.isLt)⟩

inductive Step (H : Nat) : Fin M → Command M → Obs → Fin M → Prop where
  | advance : Step H s .advance .advanced (next s)
  | check : Routes H s req slot → Step H s (.check req) (.routed slot) s

def source (H M : Nat) : TermSource (Fin M) (Command M) Obs (Diagnosis M) :=
  ⟨⟨Step H, fun _ _ => True⟩, fun s (req,slot) => Routes H s req slot⟩

def table (H M : Nat) : TermEnum (Fin M) (Command M) Obs (Diagnosis M) where
  successors s
    | .advance => [(.advanced,next s)]
    | .check req => [(.routed (route H M s.val req.val),s)]
  permitted _ _ := true
  terminal s d := decide (route H M s.val d.1.val = d.2)

theorem corresponds (H M : Nat) : TermCorresponds (source H M) (table H M) := by
  refine ⟨⟨?_,fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩,?_⟩
  · intro s a o t
    constructor
    · intro h
      cases a with
      | advance =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact .advance
      | check req =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact .check ((routes_iff ..).mp rfl)
    · intro edge
      cases edge with
      | advance => exact List.mem_cons_self
      | check hr => simp [table, (routes_iff ..).mpr hr]
  · rintro s ⟨req,slot⟩
    exact decide_eq_true_iff.trans (routes_iff ..)

theorem closed (H M : Nat) (menu : List (Command M)) :
    ClosedStates (table H M).toEnumeration (List.finRange M) menu :=
  fun _ _ _ _ p _ => List.mem_finRange p.2

private def cut : List (Fin 3) := List.finRange 3
private def goal : List (Diagnosis 3) := [(0, none), (0, some 0), (0, some 1)]

local instance : DecidableEq (Diagnosis 3) := inferInstanceAs (DecidableEq (Fin 3 × Option Nat))

def solveCheck := AntichainProgress.solve (table 2 3) cut [.check 0] goal cut

private def summary := solveCheck.map fun r =>
  (certifyRankInitial (table 2 3) r.ctl r.cert r.rank cut r.b0, r.rank r.b0,
    [r.ctl.move r.b0, r.ctl.move (r.ctl.update r.b0 (.routed none)),
      r.ctl.move (r.ctl.update r.b0 (.routed (some 0))),
      r.ctl.move (r.ctl.update r.b0 (.routed (some 1)))])

set_option maxRecDepth 10000 in
theorem check_accepted : summary = some (true, 1,
    [.cont (.check 0), .stop (0, none), .stop (0, some 0), .stop (0, some 1)]) := by decide +kernel

#eval summary

end SourceOracle.Contracts.BoundedTags
