import Pigeonhole
import ProgressSynthesize

namespace SourceOracle.Contracts.ExactDedupNat
open Core3 (Moore)
open Synthesis Synthesis.Terminal

abbrev Subset := Nat → Bool

def empty : Subset := fun _ => false
def insert (seen : Subset) (i : Nat) : Subset := fun j => if j = i then true else seen j

theorem insert_exact (seen : Subset) (i j : Nat) : insert seen i j = true ↔ j = i ∨ seen j = true := by
  by_cases e : j = i <;> simp [insert,e]

theorem records_exact (xs : List Nat) (seen : Subset) (j : Nat) :
    xs.foldl insert seen j = true ↔ j ∈ xs ∨ seen j = true := by
  induction xs generalizing seen with
  | nil => simp
  | cons i xs ih => simp [ih,insert_exact,or_assoc,or_comm]

inductive State where
  | recording (seen : Subset) (cursor : Nat)
  | probing (seen : Subset) (cursor : Nat)
  | asked (seen : Subset) (query : Nat)

inductive Obs where
  | skip | record (i : Nat) | beginQuery | query (i : Nat)
  deriving DecidableEq, Repr

def initial : State := .recording empty 0

/-- A single poll is the controller command. The participant selects each
record and the final query using finite cursor walks. There are at most
three successors at any state, even though identities are unbounded. -/
inductive Step : State → Unit → Obs → State → Prop where
  | recordSkip : Step (.recording f i) () .skip (.recording f (i+1))
  | record : Step (.recording f i) () (.record i) (.recording (insert f i) 0)
  | beginQuery : Step (.recording f i) () .beginQuery (.probing f 0)
  | querySkip : Step (.probing f i) () .skip (.probing f (i+1))
  | query : Step (.probing f i) () (.query i) (.asked f i)

private def permitted : State → Prop
  | .asked .. => False
  | _ => True

private def truth : State → Bool → Prop
  | .asked f i, b => b = f i
  | _, _ => False

def source : TermSource State Unit Obs Bool := ⟨⟨Step,fun s _ => permitted s⟩,truth⟩

def table : TermEnum State Unit Obs Bool where
  successors
    | .recording f i, _ => [(.skip,.recording f (i+1)),(.record i,.recording (insert f i) 0),
        (.beginQuery,.probing f 0)]
    | .probing f i, _ => [(.skip,.probing f (i+1)),(.query i,.asked f i)]
    | .asked .., _ => []
  permitted s _ := match s with | .asked .. => false | _ => true
  terminal
    | .asked f i, b => decide (b = f i)
    | _, _ => false

theorem corresponds : TermCorresponds source table := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro s ⟨⟩ o t
    constructor
    · intro h
      cases s with
      | recording =>
        rcases List.mem_cons.mp h with first | rest
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
          exact .recordSkip
        · rcases List.mem_cons.mp rest with second | last
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj second
            exact .record
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
            exact .beginQuery
      | probing =>
        rcases List.mem_cons.mp h with first | last
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
          exact .querySkip
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
          exact .query
      | asked => cases h
    · intro h
      cases h with
      | recordSkip | querySkip => exact List.mem_cons_self
      | record | query => exact List.mem_cons_of_mem _ List.mem_cons_self
      | beginQuery => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro s a
    cases s with
    | recording | probing => exact ⟨fun _ => trivial,fun _ => rfl⟩
    | asked => exact ⟨(fun h => by cases h), False.elim⟩
  · intro s b
    cases s with
    | recording | probing => exact ⟨(fun h => by cases h),False.elim⟩
    | asked => exact decide_eq_true_iff

abbrev Mode := Subset ⊕ Bool

def controller : Moore (Action Unit Bool) Obs Mode where
  move
    | .inl _ => .cont ()
    | .inr b => .stop b
  update q o := match q,o with
    | .inl f, .record i => .inl (insert f i)
    | .inl f, .query i => .inr (f i)
    | q, _ => q

private def Tracks : State → Mode → Prop
  | .recording f _, q | .probing f _, q => q = .inl f
  | .asked f i, q => q = .inr (f i)

private theorem tracks_step (edge : Step s a o t) (before : Tracks s q) :
    Tracks t (controller.update q o) := by
  cases edge <;> cases before <;> rfl

private theorem tracks_path (path : TerminalPath source controller n s q t p) (before : Tracks s q) :
    Tracks t p := by
  induction path with
  | here => exact before
  | next _ edge _ ih => exact ih (tracks_step edge before)

theorem exact_controller_safe (n : Nat) : TerminalSafe source controller n initial (.inl empty) := by
  intro t q path
  have h := tracks_path path rfl
  cases t with
  | recording => cases h; exact ⟨trivial,_,_,Step.recordSkip⟩
  | probing => cases h; exact ⟨trivial,_,_,Step.querySkip⟩
  | asked => cases h; exact rfl

private theorem after_edge {ctl : Moore (Action Unit Bool) Obs K}
    (noReport : ∀ b, ¬ source.terminal s b) (edge : Step s () o t)
    (safe : ∀ n, TerminalSafe source ctl n s q) :
    ∀ n, TerminalSafe source ctl n t (ctl.update q o) := by
  have move : ctl.move q = .cont () := by
    have atStart := safe 0 _ _ (.here 0 _ _)
    cases hm : ctl.move q with
    | stop d => rw [hm] at atStart; exact (noReport d atStart).elim
    | cont a => cases a; rfl
  exact fun n u p tail => safe (n+1) u p (.next move edge tail)

private def skips (ctl : Moore (Action Unit Bool) Obs K) (q : K) : Nat → K
  | 0 => q
  | n+1 => ctl.update (skips ctl q n) .skip

private theorem after_skips {ctl : Moore (Action Unit Bool) Obs K} {family : Nat → State}
    (noReport : ∀ i b, ¬ source.terminal (family i) b)
    (edge : ∀ i, Step (family i) () .skip (family (i+1)))
    (safe : ∀ n, TerminalSafe source ctl n (family 0) q) (i : Nat) :
    ∀ n, TerminalSafe source ctl n (family i) (skips ctl q i) := by
  induction i with
  | zero => exact safe
  | succ i ih => exact after_edge (noReport i) (edge i) ih

private def singletonMode (ctl : Moore (Action Unit Bool) Obs K) (q : K) (i : Nat) : K :=
  ctl.update (ctl.update (skips ctl q i) (.record i)) .beginQuery

private theorem singleton_safe {ctl : Moore (Action Unit Bool) Obs K}
    (safe : ∀ n, TerminalSafe source ctl n initial q) (i : Nat) :
    ∀ n, TerminalSafe source ctl n (.probing (insert empty i) 0) (singletonMode ctl q i) := by
  have prefixSafe := after_skips (family := .recording empty) (fun _ _ bad => bad)
    (fun _ => .recordSkip) safe i
  have recorded := after_edge (s := .recording empty i) (fun _ bad => bad) Step.record prefixSafe
  exact after_edge (s := .recording (insert empty i) 0) (fun _ bad => bad) Step.beginQuery recorded

private theorem answer_at {ctl : Moore (Action Unit Bool) Obs K}
    (safe : ∀ n, TerminalSafe source ctl n (.probing f 0) q) (i : Nat) :
    ctl.move (ctl.update (skips ctl q i) (.query i)) = .stop (f i) := by
  have h := after_skips (family := .probing f) (fun _ _ bad => bad) (fun _ => .querySkip) safe i
  have atQuery := after_edge (s := .probing f i) (fun _ bad => bad) Step.query h 0 _ _ (.here 0 _ _)
  cases move : ctl.move (ctl.update (skips ctl q i) (.query i)) with
  | cont a => rw [move] at atQuery; exact False.elim atQuery.1
  | stop b => rw [move] at atQuery; exact congrArg Action.stop atQuery

theorem no_finite_controller (ctl : Moore (Action Unit Bool) Obs (Fin k)) (q : Fin k) :
    ¬ ∀ n, TerminalSafe source ctl n initial q := by
  intro safe
  obtain ⟨i,j,distinct,merged⟩ := pigeonhole (fun i : Fin (k+1) => singletonMode ctl q i.val)
  have yes := answer_at (singleton_safe safe i.val) i.val
  have no := answer_at (singleton_safe safe j.val) i.val
  change singletonMode ctl q i.val = singletonMode ctl q j.val at merged
  rw [merged] at yes
  have contradiction := Action.stop.inj (yes.symm.trans no)
  have distinctVal : i.val ≠ j.val := fun eq => distinct (Fin.ext eq)
  simp [insert,empty,distinctVal] at contradiction

/-- The participant need not finish scanning. The exact-dedup objective
requires readiness and an exact report when a finite query is supplied. -/
theorem no_unconditional_horizon (ctl : Moore (Action Unit Bool) Obs K)
    (k : Nat) (q : K) (seen : Subset) (i : Nat) :
    ¬ ReachesStop source ctl k (.probing seen i) q := by
  induction k generalizing i q with
  | zero => intro h; cases h with | stop _ bad => exact bad
  | succ k ih =>
    intro h
    cases h with
    | stop _ bad => exact bad
    | @cont _ _ _ a _ _ next =>
      cases a
      exact ih _ _ (next .skip _ .querySkip)

/-- Exact encoding preserves joint rows in both directions (not only one
trace inclusion), permission, and every terminal predicate. -/
structure Faithful (target : TermSource S Unit Obs Bool) (code : State → S) : Prop where
  forth : ∀ s o t, Step s () o t → target.step (code s) () o (code t)
  back : ∀ s o u, target.step (code s) () o u → ∃ t, Step s () o t ∧ code t = u
  permission : ∀ s, target.permitted (code s) () ↔ source.permitted s ()
  reports : ∀ s b, target.terminal (code s) b ↔ source.terminal s b

private theorem next_unique (h₁ : Step s a o t₁) (h₂ : Step s a o t₂) : t₁ = t₂ := by
  cases h₁ <;> cases h₂ <;> rfl

private theorem match_codes {target : TermSource S Unit Obs Bool} {code : State → S}
    (faithful : Faithful target code) (eq : code s = code u)
    (left : Step s () o t) (right : Step u () o v) : code t = code v := by
  obtain ⟨endpt,edge,he⟩ := faithful.back u o _ (eq ▸ faithful.forth s o t left)
  rw [next_unique edge right] at he
  exact he.symm

/-- Every two distinct Boolean subsets, not just distinct singleton
histories, must have distinct codes at the common cursor-zero cut. -/
theorem cut_encoding_injective {target : TermSource S Unit Obs Bool} {code : State → S}
    (faithful : Faithful target code) (eq : code (.probing f 0) = code (.probing g 0)) : f = g := by
  have walk (i : Nat) : code (.probing f i) = code (.probing g i) := by
    induction i with
    | zero => exact eq
    | succ i ih => exact match_codes faithful ih .querySkip .querySkip
  funext i
  have answer := match_codes faithful (walk i) Step.query Step.query
  exact (faithful.reports (.asked g i) (f i)).mp
    (answer ▸ (faithful.reports (.asked f i) (f i)).mpr rfl)

private inductive Reachable : State → Prop where
  | start : Reachable initial
  | next : Reachable s → Step s () o t → Reachable t

private theorem singleton_reaches (i : Nat) : Reachable (.probing (insert empty i) 0) := by
  have walk (j : Nat) : Reachable (.recording empty j) := by
    induction j with
    | zero => exact .start
    | succ j ih => exact .next ih .recordSkip
  exact .next (.next (walk i) .record) .beginQuery

/-- Finite choice over an explicitly given list is proved by induction in
Prop; no equality decider for the target carrier is needed. -/
private theorem covered_indices (xs : List S) (f : Fin n → S) (covers : ∀ i, f i ∈ xs) :
    ∃ indices : Fin n → Fin xs.length, ∀ i, xs[(indices i).val] = f i := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (covers 0)
    obtain ⟨indices,h⟩ := ih (fun i => f i.succ) (fun i => covers i.succ)
    refine ⟨Fin.cases ⟨j,hj⟩ indices,?_⟩
    intro i
    refine Fin.cases (by simpa using eq) (fun k => by simpa using h k) i

theorem no_finite_closed_presentation {target : TermSource S Unit Obs Bool} {code : State → S}
    (faithful : Faithful target code) (e : TermEnum S Unit Obs Bool) (rows : TermCorresponds target e)
    (xs : List S) (closed : ClosedStates e.toEnumeration xs [()]) : code initial ∉ xs := by
  intro launch
  have covered {s} (reachable : Reachable s) : code s ∈ xs := by
    induction reachable with
    | start => exact launch
    | next _ edge ih =>
      exact closed _ ih () List.mem_cons_self (_, _)
        ((rows.1.1 ..).mpr (faithful.forth _ _ _ edge))
  let f (i : Fin (xs.length+1)) := code (.probing (insert empty i.val) 0)
  obtain ⟨indices,atIndex⟩ := covered_indices xs f (fun i => covered (singleton_reaches i.val))
  obtain ⟨i,j,distinct,eq⟩ := pigeonhole indices
  have same : f i = f j := (atIndex i).symm.trans
    ((congrArg (fun p : Fin xs.length => xs[p.val]'p.isLt) eq).trans (atIndex j))
  have masks := cut_encoding_injective faithful same
  have cell := congrFun masks i.val
  have distinctVal : i.val ≠ j.val := fun h => distinct (Fin.ext h)
  simp [insert,empty,distinctVal] at cell

end SourceOracle.Contracts.ExactDedupNat
