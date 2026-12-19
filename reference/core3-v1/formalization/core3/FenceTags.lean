import BoundedTags
import Fence

namespace SourceOracle.Contracts.FenceTags
open Core3 (Moore StepTrace)
open Synthesis Synthesis.Terminal
open Fence (Command)

inductive Obs where
  | acquired | accepted | stale | spent
  deriving DecidableEq, Repr

/-- A holder has at most one outstanding generation, with a one-shot bit.
Reacquiring the same holder overwrites its slot; raw token copies are not inputs. -/
structure State (h : Nat) (Tag : Type) where
  cur : Tag
  slots : Fin h → Option (Tag × Bool)

abbrev Plant (h : Nat) := State h Nat
abbrev Model (h M : Nat) := State h (Fin M)
abbrev Diagnosis (h : Nat) := Fin h × Bool

variable {h H D M : Nat} {s : Plant h}

def initial : Plant h := ⟨0, fun _ => none⟩

def tag (pos : 0 < M) (g : Nat) : Fin M := ⟨g % M, Nat.mod_lt _ pos⟩

def next (cur : Fin M) : Fin M := tag (Nat.zero_lt_of_lt cur.isLt) (cur.val + 1)

theorem tag_next (pos : 0 < M) (g : Nat) : next (tag pos g) = tag pos (g + 1) :=
  Fin.ext (Nat.mod_add_mod ..)

def age (cur req : Fin M) : Nat := BoundedTags.decodedAge M cur.val req.val

theorem age_exact (pos : 0 < M) (le : g ≤ n) (bound : n - g < M) :
    age (tag pos n) (tag pos g) = n - g :=
  BoundedTags.decodedAge_eq (Nat.lt_succ_of_le le) bound

private def put (s : State h T) (i : Fin h) (x : T × Bool) : State h T :=
  ⟨s.cur, fun j => if j.val = i.val then some x else s.slots j⟩

private def acquire (window : Nat) (distance : T → T → Nat) (succ : T → T)
    (s : State h T) (i : Fin h) : State h T :=
  put ⟨succ s.cur, fun j => (s.slots j).filter (fun p => decide (distance s.cur p.1 + 1 < window))⟩
    i (succ s.cur, false)

/-- `issued` excludes future tokens in the logical plant. The source guard
additionally excludes age ≥ H+D, before the atomic check/effect row. -/
private def row (H D : Nat) (issued : T → T → Bool) (distance : T → T → Nat) (succ : T → T)
    (s : State h T) : Command h → Option (Obs × State h T)
  | .acquire i => some (.acquired, acquire (H+D) distance succ s i)
  | .act i => (s.slots i).bind fun (req, used) =>
    if issued s.cur req && decide (distance s.cur req < H+D) then
      some (if distance s.cur req < H then
        if used then (.spent,s) else (.accepted,put s i (req,true))
      else (.stale,s))
    else none

private def verdict (H : Nat) (issued : T → T → Bool) (distance : T → T → Nat)
    (s : State h T) (i : Fin h) : Bool :=
  (s.slots i).any fun p => issued s.cur p.1 && decide (distance s.cur p.1 < H)

private def semantics (f : S → Command h → Option (Obs × S)) (v : S → Fin h → Bool) :
    TermSource S (Command h) Obs (Diagnosis h) :=
  ⟨⟨fun s a o t => f s a = some (o,t), fun s a => (f s a).isSome = true⟩,
    fun s (i,b) => v s i = b⟩

private def issued (cur req : Nat) : Bool := decide (req ≤ cur)
private def concreteRow (H D : Nat) : Plant h → Command h → Option (Obs × Plant h) :=
  row H D issued Nat.sub (· + 1)
private def modularRow (H D : Nat) : Model h M → Command h → Option (Obs × Model h M) :=
  row H D (fun _ _ => true) age next

def source (h H D : Nat) : TermSource (Plant h) (Command h) Obs (Diagnosis h) :=
  semantics (concreteRow H D) (verdict H issued Nat.sub)

def modularSource (h H D M : Nat) : TermSource (Model h M) (Command h) Obs (Diagnosis h) :=
  semantics (modularRow H D) (verdict H (fun _ _ => true) age)

def table (h H D M : Nat) : TermEnum (Model h M) (Command h) Obs (Diagnosis h) where
  successors s a := (modularRow H D s a).toList
  permitted s a := (modularRow H D s a).isSome
  terminal s d := decide (verdict H (fun _ _ => true) age s d.1 = d.2)

theorem corresponds (h H D M : Nat) : TermCorresponds (modularSource h H D M) (table h H D M) :=
  ⟨⟨fun s a o t => by
      change (o,t) ∈ (modularRow H D s a).toList ↔ modularRow H D s a = some (o,t)
      cases modularRow H D s a with
      | none => simp
      | some p => rw [Option.toList_some, List.mem_singleton, Option.some.injEq, eq_comm],
    fun _ _ => Iff.rfl⟩, fun _ _ => decide_eq_true_iff⟩

def Valid (H D : Nat) (s : Plant h) : Prop :=
  ∀ i g b, s.slots i = some (g,b) → g ≤ s.cur ∧ s.cur - g < H+D

def project (pos : 0 < M) (s : Plant h) : Model h M :=
  ⟨tag pos s.cur, fun i => (s.slots i).map (Prod.map (tag pos) id)⟩

private theorem project_put (pos : 0 < M) (s : Plant h) (i : Fin h) (g : Nat) (b : Bool) :
    project pos (put s i (g,b)) = put (project pos s) i (tag pos g,b) := by
  unfold project put
  congr 1
  funext j
  by_cases e : j.val = i.val <;> simp [e]

private theorem project_acquire (pos : 0 < M) (bound : H+D ≤ M) (v : Valid H D s) (i : Fin h) :
    project pos (acquire (H+D) Nat.sub (· + 1) s i) = acquire (H+D) age next (project pos s) i := by
  unfold acquire
  rw [project_put, ← tag_next pos s.cur]
  congr 1
  unfold project
  congr 1
  · exact (tag_next pos s.cur).symm
  · funext j
    cases e : s.slots j with
    | none => simp [e]
    | some p =>
      obtain ⟨g,b⟩ := p
      have ⟨le, old⟩ := v j g b e
      have dec := age_exact pos le (old.trans_le bound)
      change ((s.slots j).filter fun p => decide (s.cur-p.1+1 < H+D)).map (Prod.map (tag pos) id) =
        ((s.slots j).map (Prod.map (tag pos) id)).filter (fun p => decide (age (tag pos s.cur) p.1+1 < H+D))
      by_cases keep : s.cur-g+1 < H+D <;> simp [e, Option.filter_some, dec, keep]

theorem project_row (pos : 0 < M) (bound : H+D ≤ M) (v : Valid H D s) (a : Command h) :
    (concreteRow H D s a).map (Prod.map id (project pos)) = modularRow H D (project pos s) a := by
  cases a with
  | acquire i => simp [concreteRow, modularRow, row, project_acquire pos bound v i]
  | act i =>
    cases e : s.slots i with
    | none => simp [concreteRow, modularRow, row, project, e]
    | some p =>
      obtain ⟨g,b⟩ := p
      have ⟨le, old⟩ := v i g b e
      have dec := age_exact pos le (old.trans_le bound)
      simp only [concreteRow, modularRow, row, project, e, Option.map_some, Prod.map_apply, id_eq,
        Option.bind_some, dec, issued, decide_eq_true le, Bool.true_and]
      by_cases live : s.cur - g < H <;> cases b <;> simp [live, old]
      all_goals first | exact project_put pos s i g true | rfl

theorem valid_initial : Valid H D (initial (h := h)) := by
  intro i g b e
  cases e

private theorem valid_put (v : Valid H D s) (le : g ≤ s.cur) (w : s.cur - g < H+D)
    (i : Fin h) (b : Bool) : Valid H D (put s i (g,b)) := by
  intro j g' b' e
  by_cases eq : j.val = i.val
  · have hg : g = g' := by simpa [put, eq] using congrArg (Option.map Prod.fst) e
    exact hg ▸ ⟨le,w⟩
  · exact v j g' b' (by simpa [put, eq] using e)

private theorem valid_acquire (live : 0 < H) (v : Valid H D s) (i : Fin h) :
    Valid H D (acquire (H+D) Nat.sub (· + 1) s i) := by
  let base : Plant h := ⟨s.cur+1, fun j => (s.slots j).filter (fun p => decide (s.cur-p.1+1 < H+D))⟩
  have baseValid : Valid H D base := by
    intro j g b e
    change (s.slots j).filter _ = some (g,b) at e
    have ⟨hx, age⟩ := Option.filter_eq_some_iff.mp e
    have le := (v j g b hx).1
    exact ⟨le.trans (Nat.le_succ _), by rw [Nat.succ_sub le]; exact of_decide_eq_true age⟩
  exact valid_put baseValid (Nat.le_refl _) (by simpa [base] using live.trans_le (Nat.le_add_right H D)) i false

theorem valid_step (live : 0 < H) (v : Valid H D s) (edge : (source h H D).step s a o t) :
    Valid H D t := by
  change concreteRow H D s a = some (o,t) at edge
  cases a with
  | acquire i =>
    have e := congrArg (Option.map Prod.snd) edge
    change some (acquire (H+D) Nat.sub (· + 1) s i) = some t at e
    exact Option.some.inj e ▸ valid_acquire live v i
  | act i =>
    unfold concreteRow row at edge
    cases e : s.slots i with
    | none => simp [e] at edge
    | some p =>
      obtain ⟨g,b⟩ := p
      have ⟨le, w⟩ := v i g b e
      by_cases l : s.cur - g < H <;> cases b <;>
        simp [e, issued, le, w, l] at edge <;> rcases edge with ⟨_,rfl⟩
      · exact valid_put v le w i true
      · exact v
      · exact v
      · exact v

theorem permissions (pos : 0 < M) (bound : H+D ≤ M) (v : Valid H D s) (a : Command h) :
    (source h H D).permitted s a ↔ (modularSource h H D M).permitted (project pos s) a := by
  change (concreteRow H D s a).isSome = true ↔ (modularRow H D (project pos s) a).isSome = true
  rw [← project_row pos bound v a]
  cases concreteRow H D s a <;> rfl

theorem truth (pos : 0 < M) (bound : H+D ≤ M) (v : Valid H D s) (d : Diagnosis h) :
    (source h H D).terminal s d ↔ (modularSource h H D M).terminal (project pos s) d := by
  obtain ⟨i,b⟩ := d
  change verdict H issued Nat.sub s i = b ↔ verdict H (fun _ _ => true) age (project pos s) i = b
  cases e : s.slots i with
  | none => simp [verdict, project, e]
  | some p =>
    obtain ⟨g,used⟩ := p
    have ⟨le, w⟩ := v i g used e
    simp [verdict, project, e, issued, le, age_exact pos le (w.trans_le bound)]

theorem forth (pos : 0 < M) (bound : H+D ≤ M) (v : Valid H D s)
    (edge : (source h H D).step s a o t) : (modularSource h H D M).step (project pos s) a o (project pos t) := by
  change concreteRow H D s a = some (o,t) at edge
  change modularRow H D (project pos s) a = some (o,project pos t)
  rw [← project_row pos bound v a, edge]
  rfl

theorem back (pos : 0 < M) (bound : H+D ≤ M) (v : Valid H D s)
    (edge : (modularSource h H D M).step (project pos s) a o t) :
    ∃ u, (source h H D).step s a o u ∧ project pos u = t := by
  change modularRow H D (project pos s) a = some (o,t) at edge
  rw [← project_row pos bound v a] at edge
  cases e : concreteRow H D s a with
  | none => simp [e] at edge
  | some p =>
    obtain ⟨q,u⟩ := p
    simp only [e, Option.map_some, Prod.map_apply, id_eq, Option.some.injEq, Prod.mk.injEq] at edge
    exact ⟨u, edge.1 ▸ e, edge.2⟩

theorem fence_progress_lifts (live : 0 < H) (bound : H+D ≤ M) (v : Valid H D s)
    {ctl : Moore (Action (Command h) (Diagnosis h)) Obs K}
    (progress : ReachesStop (modularSource h H D M) ctl k (project (live.trans_le ((Nat.le_add_right H D).trans bound)) s) q) :
    ReachesStop (source h H D) ctl k s q := by
  let pos : 0 < M := live.trans_le ((Nat.le_add_right H D).trans bound)
  generalize eq : project pos s = t at progress
  induction progress generalizing s with
  | stop hm ht => exact .stop hm ((truth pos bound v _).mpr (eq.symm ▸ ht))
  | @cont _ t _ a hm ready _ ih =>
    subst t
    obtain ⟨p,o,u,edge⟩ := ready
    obtain ⟨x,hx,_⟩ := back pos bound v edge
    exact .cont hm ⟨(permissions pos bound v a).mpr p,o,x,hx⟩ (fun r y step =>
      ih r (project pos y) (forth pos bound v step) (valid_step live v step) rfl)

private def vectors (alphabet : List T) : (h : Nat) → List (Fin h → T)
  | 0 => [Fin.elim0]
  | h+1 => alphabet.flatMap fun x => (vectors alphabet h).map (Fin.cases x)

private theorem vectors_complete {alphabet : List T} (complete : ∀ x, x ∈ alphabet) (f : Fin h → T) :
    f ∈ vectors alphabet h := by
  induction h with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ h ih =>
    let tail := fun i : Fin h => f i.succ
    exact List.mem_flatMap.mpr ⟨f 0,complete _,List.mem_map.mpr
      ⟨tail,ih tail,funext fun i => Fin.cases (by simp) (fun _ => by simp [tail]) i⟩⟩

private def cells (M : Nat) : List (Option (Fin M × Bool)) :=
  none :: (List.finRange M).flatMap fun t => [some (t,false),some (t,true)]

private theorem cells_complete (x : Option (Fin M × Bool)) : x ∈ cells M := by
  rcases x with _ | ⟨t,b⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,List.mem_finRange t,by cases b <;> simp⟩)

def states (h M : Nat) : List (Model h M) :=
  (List.finRange M).flatMap fun cur => (vectors (cells M) h).map (State.mk cur)

theorem closed (h H D M : Nat) (menu : List (Command h)) :
    ClosedStates (table h H D M).toEnumeration (states h M) menu := by
  intro _ _ _ _ p _
  exact List.mem_flatMap.mpr ⟨p.2.cur,List.mem_finRange _,List.mem_map.mpr
    ⟨p.2.slots,vectors_complete cells_complete _,rfl⟩⟩

private theorem act_row (hx : s.slots i = some (g,b)) (le : g ≤ s.cur) (w : s.cur-g < H+D) :
    concreteRow H D s (.act i) =
      some (if s.cur-g < H then
        if b then (.spent,s) else (.accepted,put s i (g,true))
      else (.stale,s)) := by simp [concreteRow, row, hx, issued, le, w]

theorem admits_only_live_unused (edge : (source h H D).step s (.act i) .accepted t) :
    ∃ g, s.slots i = some (g,false) ∧ g ≤ s.cur ∧ s.cur-g < H ∧
      t = put s i (g,true) := by
  change concreteRow H D s (.act i) = some (.accepted,t) at edge
  cases hx : s.slots i with
  | none => simp [concreteRow, row, hx] at edge
  | some p =>
    obtain ⟨g,b⟩ := p
    by_cases le : g ≤ s.cur
    · by_cases l : s.cur-g < H
      · have w := l.trans_le (Nat.le_add_right H D)
        rw [act_row hx le w, ite_eq_left l] at edge
        cases b <;> simp at edge
        exact ⟨g,rfl,le,l,edge.symm⟩
      · simp [concreteRow, row, hx, issued, l] at edge
    · simp [concreteRow, row, hx, issued, le] at edge

theorem revoked_is_stale (hx : s.slots i = some (g,b)) (le : g ≤ s.cur)
    (stale : H ≤ s.cur-g) (inside : s.cur-g < H+D) :
    (source h H D).step s (.act i) .stale s :=
  (act_row hx le inside).trans (by rw [ite_eq_right (Nat.not_lt_of_ge stale)])

theorem outside_is_disabled (hx : s.slots i = some (g,b)) (outside : H+D ≤ s.cur-g) :
    ¬ (source h H D).permitted s (.act i) := by
  simp [source, semantics, concreteRow, row, hx, Nat.not_lt_of_ge outside]

/-- Old unused generations can only survive; no step reintroduces one.
`j` may be any holder, not just the holder addressed by the transition. -/
private theorem past_unused (v : Valid H D s) (edge : (source h H D).step s a o t) :
    s.cur ≤ t.cur ∧ ∀ j g, g ≤ s.cur → t.slots j = some (g,false) → s.slots j = some (g,false) := by
  change concreteRow H D s a = some (o,t) at edge
  cases a with
  | acquire i =>
    have eq : acquire (H+D) Nat.sub (· + 1) s i = t :=
      congrArg Prod.snd (Option.some.inj edge)
    subst t
    refine ⟨Nat.le_succ _, fun j g le hx => ?_⟩
    by_cases same : j.val = i.val
    · have eq : s.cur+1 = g := by simpa [acquire, put, same] using hx
      exact False.elim (Nat.not_succ_le_self _ (eq ▸ le))
    · exact (by simpa [acquire, put, same] using hx :
        s.slots j = some (g,false) ∧ s.cur-g+1 < H+D).1
  | act i =>
    cases hx : s.slots i with
    | none => simp [concreteRow, row, hx] at edge
    | some p =>
      obtain ⟨g,b⟩ := p
      obtain ⟨le,w⟩ := v i g b hx
      rw [act_row hx le w] at edge
      by_cases live : s.cur-g < H <;> cases b <;>
        simp [live] at edge <;> rcases edge with ⟨_,rfl⟩
      · refine ⟨Nat.le_refl _, fun j _ _ kept => ?_⟩
        by_cases same : j.val = i.val
        · simp [put, same] at kept
        · simpa [put, same] using kept
      · exact ⟨Nat.le_refl _, fun _ _ _ k => k⟩
      · exact ⟨Nat.le_refl _, fun _ _ _ k => k⟩
      · exact ⟨Nat.le_refl _, fun _ _ _ k => k⟩

theorem past_unused_on_path (live : 0 < H) (v : Valid H D s)
    (path : StepTrace (source h H D).step s word t) :
    s.cur ≤ t.cur ∧ ∀ j g, g ≤ s.cur → t.slots j = some (g,false) → s.slots j = some (g,false) := by
  induction path with
  | nil => exact ⟨Nat.le_refl _, fun _ _ _ x => x⟩
  | cons edge _ ih =>
    obtain ⟨one, old⟩ := past_unused v edge
    obtain ⟨rest, kept⟩ := ih (valid_step live v edge)
    exact ⟨one.trans rest, fun j g le hx => old j g le (kept j g (le.trans one) hx)⟩

/-- No second effect for the same live slot/generation, however many
replacement or act edges intervene. Reacquisition confers a different generation. -/
theorem once_per_slot (live : 0 < H) (v : Valid H D s) (hx : s.slots i = some (g,false))
    (first : (source h H D).step s (.act i) .accepted t)
    (later : StepTrace (source h H D).step t word u) :
    u.slots i ≠ some (g,false) := by
  obtain ⟨g',slot,le,_,rfl⟩ := admits_only_live_unused first
  have eq : g' = g := congrArg Prod.fst (Option.some.inj (slot.symm.trans hx))
  subst g'
  intro again
  have no := (past_unused_on_path live (valid_step live v first) later).2 i g le again
  simp [put] at no

def UniqueUnused (s : Plant h) : Prop :=
  ∀ i j g, s.slots i = some (g,false) → s.slots j = some (g,false) → i = j

private theorem unique_step (live : 0 < H) (v : Valid H D s) (unique : UniqueUnused s)
    (edge : (source h H D).step s a o t) : UniqueUnused t := by
  have past := (past_unused v edge).2
  have target := valid_step live v edge
  intro i j g hi hj
  by_cases old : g ≤ s.cur
  · exact unique i j g (past i g old hi) (past j g old hj)
  change concreteRow H D s a = some (o,t) at edge
  cases a with
  | acquire k =>
    have eq : acquire (H+D) Nat.sub (· + 1) s k = t :=
      congrArg Prod.snd (Option.some.inj edge)
    subst t
    have owner (x : Fin h) (hx : (acquire (H+D) Nat.sub (· + 1) s k).slots x = some (g,false)) :
        x = k := by
      by_cases same : x.val = k.val
      · exact Fin.ext same
      · have kept : s.slots x = some (g,false) ∧ s.cur-g+1 < H+D := by
          simpa [acquire, put, same] using hx
        exact False.elim (old (v x g false kept.1).1)
    exact (owner i hi).trans (owner j hj).symm
  | act k =>
    have same : t.cur = s.cur := by
      cases hx : s.slots k with
      | none => simp [concreteRow,row,hx] at edge
      | some entry =>
        obtain ⟨r,b⟩ := entry
        obtain ⟨le,w⟩ := v k r b hx
        rw [act_row hx le w] at edge
        by_cases ok : s.cur-r < H <;> cases b <;>
          simp [ok] at edge <;> rcases edge with ⟨_,rfl⟩ <;> rfl
    exact False.elim (old (same ▸ (target i g false hi).1))

private theorem valid_unique_path (live : 0 < H) (v : Valid H D s) (unique : UniqueUnused s)
    (path : StepTrace (source h H D).step s word t) : Valid H D t ∧ UniqueUnused t := by
  induction path with
  | nil => exact ⟨v,unique⟩
  | cons edge _ ih => exact ih (valid_step live v edge) (unique_step live v unique edge)

/-- Starting empty, an admitted generation can never be admitted again, even
by a different holder. In particular this holds for the sole live slot at H=1. -/
theorem once_per_generation (live : 0 < H)
    (history : StepTrace (source h H D).step initial before s)
    (slot : s.slots i = some (g,false)) (first : (source h H D).step s (.act i) .accepted t)
    (later : StepTrace (source h H D).step t suffix u) (j : Fin h) :
    u.slots j ≠ some (g,false) := by
  have ⟨v,unique⟩ := valid_unique_path live valid_initial (fun _ _ _ bad _ => by cases bad) history
  intro hx
  have old := (v i g false slot).1
  have atStart := (past_unused_on_path live v (.cons first later)).2 j g old hx
  have same := unique j i g atStart slot
  subst j
  exact once_per_slot live v slot first later hx

private def old : Fin 2 := 0
private def newest : Fin 2 := 1

private def afterFirst (H D : Nat) : Plant 2 := acquire (H+D) Nat.sub (· + 1) initial old

private def replaceMany (H D : Nat) : Nat → Plant 2
  | 0 => afterFirst H D
  | k+1 => acquire (H+D) Nat.sub (· + 1) (replaceMany H D k) newest

private theorem replaceCur (H D k : Nat) : (replaceMany H D k).cur = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

private theorem replaceOld (w : k < H+D) : (replaceMany H D k).slots old = some (1,false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have oldSlot := ih (Nat.lt_of_succ_lt w)
    simp [replaceMany, acquire, put, old, newest, replaceCur, show
      (replaceMany H D k).slots 0 = some (1,false) from oldSlot, w]

private theorem replaceNewest (H D k : Nat) : (replaceMany H D (k+1)).slots newest = some (k+2,false) := by
  simp [replaceMany, acquire, put, replaceCur]

private theorem append_trace {step : S → A → O → S → Prop}
    (first : StepTrace step a xs b) (later : StepTrace step b ys c) :
    StepTrace step a (xs ++ ys) c := by
  induction first with
  | nil => exact later
  | cons e _ ih => exact .cons e (ih later)

theorem replacement_history (H D k : Nat) :
    StepTrace (source 2 H D).step (afterFirst H D)
      (List.replicate k (.acquire newest,.acquired)) (replaceMany H D k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ']
    exact append_trace ih (.cons (by rfl) (.nil _))

/-- Same `(curTag, reqTag)` for two distinct unused holders at a reachable cut.
There is no restriction on computations a tag-only router may perform. -/
theorem holder_wraparound (pos : 0 < M) (small : M < H+D)
    (route : Fin M → Fin M → Option Nat) :
    StepTrace (source 2 H D).step initial
      ((.acquire old,.acquired) :: List.replicate M (.acquire newest,.acquired)) (replaceMany H D M) ∧
    (replaceMany H D M).slots old = some (1,false) ∧
    (replaceMany H D M).slots newest = some (M+1,false) ∧
    route (tag pos (M+1)) (tag pos 1) = route (tag pos (M+1)) (tag pos (M+1)) := by
  cases M with
  | zero => exact False.elim (Nat.not_lt_zero _ pos)
  | succ k =>
    refine ⟨.cons rfl (replacement_history ..),replaceOld small,replaceNewest ..,?_⟩
    congr 1
    apply Fin.ext
    exact (Nat.add_mod_left (k+1) 1).symm

/-- Acceptance semantics for the candidate tag-only routers. The issued-age
guard is still enforced, but logical age is not an input to `route`. -/
def TagEffect (H D : Nat) (pos : 0 < M) (route : Fin M → Fin M → Option Nat)
    (s : Plant h) (i : Fin h) (g slot : Nat) (t : Plant h) : Prop :=
  s.slots i = some (g,false) ∧ g ≤ s.cur ∧ s.cur-g < H+D ∧
    route (tag pos s.cur) (tag pos g) = some slot ∧ t = put s i (g,true)

theorem undersized_holder_rule (pos : 0 < M) (small : M < H+D)
    (route : Fin M → Fin M → Option Nat)
    (newestAdmitted : route (tag pos (M+1)) (tag pos (M+1)) = some 0) :
    (H ≤ M ∧ (source 2 H D).step (replaceMany H D M) (.act old) .stale (replaceMany H D M) ∧
      ∃ t, TagEffect H D pos route (replaceMany H D M) old 1 0 t) ∨
    (M < H ∧ route (tag pos (M+1)) (tag pos 1) ≠ some M) := by
  obtain ⟨_,oldSlot,_,collision⟩ := holder_wraparound pos small route
  have answer := collision.trans newestAdmitted
  by_cases stale : H ≤ M
  · left
    have issued : 1 ≤ (replaceMany H D M).cur := by
      rw [replaceCur]
      exact Nat.succ_le_succ (Nat.zero_le _)
    have within : (replaceMany H D M).cur - 1 < H+D := by simpa [replaceCur] using small
    exact ⟨stale,revoked_is_stale oldSlot issued (by simpa [replaceCur] using stale) within,
      ⟨_,oldSlot,issued,within,by simpa [replaceCur] using answer,rfl⟩⟩
  · exact .inr ⟨Nat.lt_of_not_ge stale,fun bad => Nat.ne_of_gt pos (Option.some.inj (bad.symm.trans answer))⟩

/-- The stale branch of the undersized-tag obstruction also occurs with a
nonempty live window; the original theorem covers the zero-window boundary. -/
theorem undersized_holder_rule_pos (hpos : 0 < H) (pos : 0 < M) (small : M < H+D)
    (route : Fin M → Fin M → Option Nat)
    (newestAdmitted : route (tag pos (M+1)) (tag pos (M+1)) = some 0) :
    (0 < H ∧ H ≤ M ∧ (source 2 H D).step (replaceMany H D M) (.act old) .stale (replaceMany H D M) ∧
      ∃ t, TagEffect H D pos route (replaceMany H D M) old 1 0 t) ∨
    (M < H ∧ route (tag pos (M+1)) (tag pos 1) ≠ some M) :=
  (undersized_holder_rule pos small route newestAdmitted).imp (fun h => ⟨hpos,h⟩) id

/-- Removing tag comparison leaves only the same presence/unused input on
both holders. A rule satisfying acceptance of the live input admits both. -/
private def tagBlindRow (rule : Bool → Bool) (s : Plant 2) : Command 2 → Obs × Plant 2
  | .acquire i => (.acquired, acquire 2 Nat.sub (· + 1) s i)
  | .act i => match s.slots i with
    | some (g,b) => if rule b then (.accepted,put s i (g,true)) else (.stale,s)
    | none => (.stale,s)

theorem tag_blind_double_admission (rule : Bool → Bool) (live : rule false = true) :
    ∃ t, StepTrace (Core3.graph (tagBlindRow rule)) (initial (h := 2))
      [(.acquire old,.acquired),(.acquire newest,.acquired),(.act old,.accepted),
        (.act newest,.accepted)] t := by
  let cut := replaceMany 1 1 1
  refine ⟨put (put cut old (1,true)) newest (2,true),
    .cons rfl (.cons (s' := cut) rfl (.cons (s' := put cut old (1,true)) ?_ (.cons ?_ (.nil _))))⟩
  · change (if rule false then _ else _) = _
    rw [live]
    rfl
  · change (if rule false then _ else _) = _
    rw [live]
    rfl

private inductive SplitCommand where
  | acquire (i : Fin 2) | checkFence (i : Fin 2) | commit (i : Fin 2)

private abbrev SplitState := Plant 2 × Option (Fin 2 × Nat)

private inductive SplitStep (pos : 0 < M) (admitTag : Fin M → Fin M → Bool) :
    SplitState → SplitCommand → Obs → SplitState → Prop where
  | acquire {s : Plant 2} : SplitStep pos admitTag (s,c) (.acquire i) .acquired
      (acquire 2 Nat.sub (· + 1) s i,c)
  | checkFence {s : Plant 2} : s.slots i = some (g,false) →
      admitTag (tag pos s.cur) (tag pos g) = true →
      SplitStep pos admitTag (s,c) (.checkFence i) .acquired (s,some (i,g))
  | commit {s : Plant 2} : SplitStep pos admitTag (s,some (i,g)) (.commit i) .accepted
      (put s i (g,true),none)

/-- One live slot (`H=1`): the already-passed check is not a fence at commit.
The witness works even at `M=1`, and also with a non-wrapping tag. -/
theorem split_commits_stale (pos : 0 < M) (admitTag : Fin M → Fin M → Bool)
    (live : admitTag (tag pos 1) (tag pos 1) = true) :
    ∃ s t, StepTrace (SplitStep pos admitTag) (initial,none)
      [(.acquire old,.acquired),(.checkFence old,.acquired),(.acquire newest,.acquired)] (s,some (old,1)) ∧
      1 ≤ s.cur - 1 ∧ SplitStep pos admitTag (s,some (old,1)) (.commit old) .accepted t :=
  ⟨_,_,.cons .acquire (.cons (.checkFence rfl live) (.cons .acquire (.nil _))),by decide,.commit⟩

end SourceOracle.Contracts.FenceTags
