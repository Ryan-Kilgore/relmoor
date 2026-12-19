import TerminalSynthesis
import Progress

namespace SourceOracle.Synthesis.Terminal.Progress
open Core3 (Moore)
open scoped List

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states : List S} {cmds : List A} {diags : List D}

/-- The zeroth layer consists of truthful stops; each successor is the semantic
one-step predecessor of the preceding layer, restricted to canonical beliefs. -/
private def lfpStep (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (U W : List (List S)) : List (List S) := U.filter (keep e states cmds diags W)

def lfpLayer (e : TermEnum S A O D) (states : List S) (cmds : List A)
    (diags : List D) : Nat → List (List S)
  | 0 => (allNonemptyBeliefs states).filter (fun B => diags.any (stopOK e B))
  | n+1 => lfpStep e states cmds diags (allNonemptyBeliefs states) (lfpLayer e states cmds diags n)

def lfpWin (e : TermEnum S A O D) (states : List S) (cmds : List A)
    (diags : List D) : List (List S) :=
  lfpLayer e states cmds diags (allNonemptyBeliefs states).length

/-- Layer membership is precisely the bounded one-step winning condition. -/
theorem mem_lfpLayer_zero {B : List S} :
    B ∈ lfpLayer e states cmds diags 0 ↔
      B ∈ allNonemptyBeliefs states ∧ ∃ d ∈ diags, ∀ s ∈ B, e.terminal s d = true := by
  simp only [lfpLayer, List.mem_filter, List.any_eq_true, stopOK, List.all_eq_true]

theorem mem_lfpLayer_succ {B : List S} {n : Nat} :
    B ∈ lfpLayer e states cmds diags (n+1) ↔
      B ∈ allNonemptyBeliefs states ∧ CanWin e states cmds diags (· ∈ lfpLayer e states cmds diags n) B := by
  simp only [lfpLayer, lfpStep, List.mem_filter, keep_iff]

theorem lfpLayer_valid {n : Nat} {B : List S}
    (h : B ∈ lfpLayer e states cmds diags n) : B ∈ allNonemptyBeliefs states := by
  cases n with
  | zero => exact mem_lfpLayer_zero.mp h |>.1
  | succ n => exact mem_lfpLayer_succ.mp h |>.1

theorem lfpLayer_step {n : Nat} {B : List S}
    (h : B ∈ lfpLayer e states cmds diags n) : B ∈ lfpLayer e states cmds diags (n+1) := by
  induction n generalizing B with
  | zero =>
    obtain ⟨valid, stop⟩ := mem_lfpLayer_zero.mp h
    exact mem_lfpLayer_succ.mpr ⟨valid, Or.inl stop⟩
  | succ n ih =>
    obtain ⟨valid, move⟩ := mem_lfpLayer_succ.mp h
    apply mem_lfpLayer_succ.mpr ⟨valid, ?_⟩
    rcases move with stop | ⟨a,ha,ready,post⟩
    · exact Or.inl stop
    · exact Or.inr ⟨a,ha,ready,fun o hn => ih (post o hn)⟩

theorem lfpLayer_mono {n m : Nat} (h : n ≤ m) {B : List S}
    (mem : B ∈ lfpLayer e states cmds diags n) : B ∈ lfpLayer e states cmds diags m := by
  induction h with
  | refl => exact mem
  | step _ ih => exact lfpLayer_step ih

/-- A uniformly bounded controller reaches the corresponding layer, for any
memory type and any nonempty canonical belief, not just an initial belief. -/
theorem reachesStop_mem_lfpLayer {src : TermSource S A O D} (rows : TermCorresponds src e)
    {M : Type*} (ctl : Moore (Action A D) O M)
    (menu : ∀ m, match ctl.move m with | .cont a => a ∈ cmds | .stop d => d ∈ diags)
    {n : Nat} {B : List S} {m : M} (valid : B ∈ allNonemptyBeliefs states)
    (progress : ∀ s ∈ B, ReachesStop src ctl n s m) :
    B ∈ lfpLayer e states cmds diags n := by
  induction n generalizing B m with
  | zero =>
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (mem_allNonemptyBeliefs.mp valid).2
    have p := progress s hs
    cases hp : ctl.move m with
    | stop d =>
      apply mem_lfpLayer_zero.mpr ⟨valid, d, by simpa [hp] using menu m, ?_⟩
      intro t ht
      have q := progress t ht
      cases q with
      | stop move truth =>
        rw [hp] at move
        cases move
        exact (rows.2 t d).mpr truth
    | cont a =>
      cases p with
      | stop move => rw [hp] at move; cases move
  | succ n ih =>
    apply mem_lfpLayer_succ.mpr ⟨valid, ?_⟩
    cases hp : ctl.move m with
    | stop d =>
      refine Or.inl ⟨d, by simpa [hp] using menu m, ?_⟩
      intro t ht
      have q := progress t ht
      cases q with
      | stop move truth => rw [hp] at move; cases move; exact (rows.2 t d).mpr truth
      | cont move => rw [hp] at move; cases move
    | cont a =>
      refine Or.inr ⟨a, by simpa [hp] using menu m, ?_, ?_⟩
      · intro t ht
        have q := progress t ht
        cases q with
        | stop move => rw [hp] at move; cases move
        | cont move ready => exact (readyTest_iff rows.1 t a).mpr (by rw [hp] at move; cases move; exact ready)
      · intro o hn
        apply ih (mem_allNonemptyBeliefs.mpr ⟨postList_canonical .., hn⟩)
        intro t ht
        obtain ⟨_,s,hs,edge⟩ := mem_postList.mp ht
        have q := progress s hs
        cases q with
        | stop move => rw [hp] at move; cases move
        | cont move _ next =>
          rw [hp] at move
          cases move
          exact next o t ((rows.1.1 ..).mp edge)

/-- Every bounded layer is closed under canonical nonempty sub-beliefs. -/
theorem lfpLayer_downward {n : Nat} {B C : List S}
    (hB : B ∈ lfpLayer e states cmds diags n)
    (hc : canon states C = C) (live : C ≠ []) (sub : C ⊆ B) :
    C ∈ lfpLayer e states cmds diags n := by
  induction n generalizing B C with
  | zero =>
    obtain ⟨_,d,hd,truth⟩ := mem_lfpLayer_zero.mp hB
    exact mem_lfpLayer_zero.mpr ⟨mem_allNonemptyBeliefs.mpr ⟨hc,live⟩,
      d,hd,fun s hs => truth s (sub hs)⟩
  | succ n ih =>
    obtain ⟨_,move⟩ := mem_lfpLayer_succ.mp hB
    apply mem_lfpLayer_succ.mpr ⟨mem_allNonemptyBeliefs.mpr ⟨hc,live⟩, ?_⟩
    rcases move with ⟨d,hd,truth⟩ | ⟨a,ha,ready,post⟩
    · exact Or.inl ⟨d,hd,fun s hs => truth s (sub hs)⟩
    · refine Or.inr ⟨a,ha,fun s hs => ready s (sub hs),fun o hn => ?_⟩
      have inc : postList e.toEnumeration states C a o ⊆ postList e.toEnumeration states B a o := by
        intro t ht
        obtain ⟨hst,s,hs,edge⟩ := mem_postList.mp ht
        exact mem_postList.mpr ⟨hst,s,sub hs,edge⟩
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
      exact ih (post o (List.ne_nil_of_mem (inc ht))) (postList_canonical ..) hn inc

theorem lfpWin_valid {B : List S} (h : B ∈ lfpWin e states cmds diags) :
    B ∈ allNonemptyBeliefs states := lfpLayer_valid h

theorem lfpWin_downward {B C : List S} (h : B ∈ lfpWin e states cmds diags)
    (hc : canon states C = C) (live : C ≠ []) (sub : C ⊆ B) :
    C ∈ lfpWin e states cmds diags := lfpLayer_downward h hc live sub

/-- Without reports, non-deadlocking closed transitions cannot enter any
finite winning layer. -/
theorem lfpLayer_nil (closed : ClosedStates e.toEnumeration states cmds) :
    ∀ n, lfpLayer e states cmds [] n = [] := by
  intro n
  induction n with
  | zero => simp [lfpLayer]
  | succ n ih =>
    suffices no : ∀ B, B ∉ lfpLayer e states cmds [] (n+1) by
      cases eq : lfpLayer e states cmds [] (n+1) with
      | nil => rfl
      | cons B rest => exact False.elim (no B (eq.symm ▸ List.mem_cons_self))
    intro B h
    obtain ⟨valid, move⟩ := mem_lfpLayer_succ.mp h
    rcases move with ⟨d,hd,_⟩ | ⟨a,ha,ready,post⟩
    · simp at hd
    · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (mem_allNonemptyBeliefs.mp valid).2
      have hss : s ∈ states :=
        (mem_canon.mp ((mem_allNonemptyBeliefs.mp valid).1.symm ▸ hs)).1
      have hr := ready s hs
      simp only [readyTest, Bool.and_eq_true, List.any_eq_true, and_true] at hr
      obtain ⟨⟨o,t⟩,edge⟩ := hr.2
      have ht : t ∈ postList e.toEnumeration states B a o :=
        mem_postList.mpr ⟨closed s hss a ha (o,t) edge,s,hs,edge⟩
      have impossible := post o (List.ne_nil_of_mem ht)
      rw [ih] at impossible
      exact List.not_mem_nil impossible

theorem lfpWin_nil (closed : ClosedStates e.toEnumeration states cmds) :
    lfpWin e states cmds [] = [] := lfpLayer_nil closed _

private theorem lfpLayer_sublist {n : Nat} :
    lfpLayer e states cmds diags n <+ allNonemptyBeliefs states := by
  cases n <;> exact List.filter_sublist

private theorem lfpLayer_filter (n : Nat) :
    lfpLayer e states cmds diags n =
      (allNonemptyBeliefs states).filter (fun B => decide (B ∈ lfpLayer e states cmds diags n)) := by
  have filter_eq (U : List (List S)) (p : List S → Bool) :
      U.filter p = U.filter (fun x => decide (x ∈ U.filter p)) := by
    apply List.filter_congr
    intro x hx
    cases hp : p x <;> simp [List.mem_filter,hx,hp]
  cases n <;> exact filter_eq ..

private theorem lfpLayer_sublist_of_subset {n m : Nat}
    (inc : lfpLayer e states cmds diags n ⊆ lfpLayer e states cmds diags m) :
    lfpLayer e states cmds diags n <+ lfpLayer e states cmds diags m := by
  have eq : (lfpLayer e states cmds diags m).filter
      (fun B => decide (B ∈ lfpLayer e states cmds diags n)) = lfpLayer e states cmds diags n := by
    conv_lhs => rw [lfpLayer_filter m]
    rw [List.filter_filter]
    conv_rhs => rw [lfpLayer_filter n]
    apply List.filter_congr
    intro B _
    by_cases h : B ∈ lfpLayer e states cmds diags n
    · simp [h,inc h]
    · simp [h]
  exact eq ▸ List.filter_sublist

theorem lfpLayer_eq_of_reverse {n : Nat}
    (rev : lfpLayer e states cmds diags (n+1) ⊆ lfpLayer e states cmds diags n) :
    lfpLayer e states cmds diags (n+1) = lfpLayer e states cmds diags n := by
  have down := lfpLayer_sublist_of_subset rev
  have up : lfpLayer e states cmds diags n <+ lfpLayer e states cmds diags (n+1) :=
    lfpLayer_sublist_of_subset (fun _ h => lfpLayer_step h)
  exact down.eq_of_length (Nat.le_antisymm down.length_le up.length_le)

theorem lfpLayer_stable {n m : Nat}
    (fixed : lfpLayer e states cmds diags (n+1) = lfpLayer e states cmds diags n)
    (le : n ≤ m) : lfpLayer e states cmds diags m = lfpLayer e states cmds diags n := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [lfpLayer, ih]
    exact fixed

/-- Record the current layer, then continue only on a strict increase. -/
def recordLayers (next : F → F) (done : F → F → Bool) : Nat → F → List F
  | 0, cur => [cur]
  | fuel+1, cur =>
    let nxt := next cur
    if done nxt cur then [cur] else cur :: recordLayers next done fuel nxt

theorem recordLayers_nonempty (next : F → F) (done : F → F → Bool) (fuel : Nat) (cur : F) :
    recordLayers next done fuel cur ≠ [] := by
  cases fuel with
  | zero => simp [recordLayers]
  | succ fuel => simp only [recordLayers]; split <;> simp

theorem recordLayers_indexed (next : F → F) (done : F → F → Bool) (rep : F → Nat → Prop)
    (step : ∀ cur n, rep cur n → rep (next cur) (n+1))
    (fuel n : Nat) (cur : F) (base : rep cur n) {i x}
    (h : (recordLayers next done fuel cur)[i]? = some x) : rep x (n+i) := by
  induction fuel generalizing n cur i with
  | zero => cases i <;> simp_all [recordLayers]
  | succ fuel ih =>
    simp only [recordLayers] at h
    split at h
    · cases i <;> simp_all
    · cases i with
      | zero => simpa using (by simpa using h : cur = x) ▸ base
      | succ i =>
        simpa only [Nat.add_succ,Nat.succ_add] using
          ih (n+1) (next cur) (step cur n base) (by simpa only [List.getElem?_cons_succ] using h)

/-- At a fuel stop the represented volume already fills the finite universe.
At an early exit the supplied comparison is exact on the represented layer. -/
theorem recordLayers_last (next : F → F) (done : F → F → Bool) (rep : F → Nat → Prop)
    (step : ∀ cur n, rep cur n → rep (next cur) (n+1))
    (stable : ∀ cur n, rep cur n → (done (next cur) cur = true ↔
      lfpLayer e states cmds diags (n+1) = lfpLayer e states cmds diags n))
    (fuel n : Nat) (cur : F) (base : rep cur n)
    (bound : (allNonemptyBeliefs states).length ≤ (lfpLayer e states cmds diags n).length + fuel) :
    ∃ x j, (recordLayers next done fuel cur).getLast? = some x ∧ j ≤ fuel ∧ rep x (n+j) ∧
      lfpLayer e states cmds diags (n+j+1) = lfpLayer e states cmds diags (n+j) := by
  have sub (k : Nat) : lfpLayer e states cmds diags k <+ lfpLayer e states cmds diags (k+1) :=
    lfpLayer_sublist_of_subset (fun _ h => lfpLayer_step h)
  induction fuel generalizing n cur with
  | zero =>
    have le := (lfpLayer_sublist (e := e) (states := states) (cmds := cmds)
      (diags := diags) (n := n+1)).length_le.trans (by simpa using bound)
    exact ⟨cur,0,rfl,Nat.le_refl _,base,(sub n).eq_of_length (Nat.le_antisymm (sub n).length_le le) |>.symm⟩
  | succ fuel ih =>
    rw [recordLayers]
    split
    next h => exact ⟨cur,0,rfl,Nat.zero_le _,base,(stable cur n base).mp h⟩
    next h =>
      have ne : (lfpLayer e states cmds diags n).length ≠ (lfpLayer e states cmds diags (n+1)).length :=
        fun eq => h ((stable cur n base).mpr ((sub n).eq_of_length eq).symm)
      have lt := Nat.lt_of_le_of_ne (sub n).length_le ne
      have b' := bound.trans (show (lfpLayer e states cmds diags n).length + (fuel+1) ≤
          (lfpLayer e states cmds diags (n+1)).length + fuel by
        rw [Nat.add_comm fuel 1, ← Nat.add_assoc]
        exact Nat.add_le_add_right lt fuel)
      obtain ⟨x,j,hx,hj,rep',fix⟩ := ih (n+1) (next cur) (step cur n base) b'
      refine ⟨x,j+1,?_,Nat.succ_le_succ hj,?_,?_⟩
      · rw [List.getLast?_cons_of_ne_nil (recordLayers_nonempty next done fuel (next cur)), hx]
      · simpa only [Nat.add_succ,Nat.succ_add] using rep'
      · simpa only [Nat.add_succ,Nat.succ_add] using fix

def layers (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) :
    List (List (List S)) :=
  let U := allNonemptyBeliefs states
  recordLayers (lfpStep e states cmds diags U) (fun W V => decide (W = V)) U.length
    (lfpLayer e states cmds diags 0)

theorem layers_indexed {i F} (h : (layers e states cmds diags)[i]? = some F) :
    F = lfpLayer e states cmds diags i := by
  simpa only [Nat.zero_add] using
    recordLayers_indexed (lfpStep e states cmds diags (allNonemptyBeliefs states)) _
      (fun W n => W = lfpLayer e states cmds diags n)
      (fun _ _ eq => by subst_vars; rfl) _ 0 _ rfl h

theorem layers_valid {F : List (List S)} (h : F ∈ layers e states cmds diags) :
    ∀ B ∈ F, B ∈ allNonemptyBeliefs states := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  rw [layers_indexed hi]
  exact fun _ h => lfpLayer_valid h

private theorem layers_last_fixed :
    ∃ F j, (layers e states cmds diags).getLast? = some F ∧ j ≤ (allNonemptyBeliefs states).length ∧
      F = lfpLayer e states cmds diags j ∧
      lfpLayer e states cmds diags (j+1) = lfpLayer e states cmds diags j := by
  simpa only [layers,Nat.zero_add] using
    recordLayers_last (e := e) (states := states) (cmds := cmds) (diags := diags)
      (lfpStep e states cmds diags (allNonemptyBeliefs states)) (fun W V => decide (W = V))
      (fun W n => W = lfpLayer e states cmds diags n)
      (fun _ _ eq => by subst_vars; rfl) (fun _ _ eq => by subst_vars; simp only [decide_eq_true_eq]; rfl)
      (allNonemptyBeliefs states).length 0 (lfpLayer e states cmds diags 0) rfl
      (Nat.le_add_left ..)

theorem layers_last : (layers e states cmds diags).getLast? = some (lfpWin e states cmds diags) := by
  obtain ⟨F,j,hF,hj,hrep,fix⟩ := layers_last_fixed (e := e) (states := states) (cmds := cmds) (diags := diags)
  rw [hF,hrep,lfpWin,lfpLayer_stable fix hj]

theorem lfpWin_fix :
    lfpLayer e states cmds diags ((allNonemptyBeliefs states).length+1) = lfpWin e states cmds diags := by
  obtain ⟨_,_,_,hj,_,fix⟩ := layers_last_fixed (e := e) (states := states) (cmds := cmds) (diags := diags)
  exact (lfpLayer_stable fix (Nat.le_succ_of_le hj)).trans (lfpLayer_stable fix hj).symm

theorem lfpLayer_eq_lfpWin_of_fix {n : Nat}
    (fix : lfpLayer e states cmds diags (n+1) = lfpLayer e states cmds diags n) :
    lfpLayer e states cmds diags n = lfpWin e states cmds diags := by
  rcases Nat.le_total n (allNonemptyBeliefs states).length with le | le
  · exact (lfpLayer_stable fix le).symm
  · exact lfpLayer_stable lfpWin_fix le

theorem lfpLayer_subset_lfpWin (n : Nat) :
    lfpLayer e states cmds diags n ⊆ lfpWin e states cmds diags := by
  intro B hB
  rcases Nat.le_total n (allNonemptyBeliefs states).length with le | le
  · exact lfpLayer_mono le hB
  · have eq := lfpLayer_stable (e := e) (cmds := cmds) (diags := diags) lfpWin_fix le
    change B ∈ lfpLayer e states cmds diags (allNonemptyBeliefs states).length
    rw [← eq]
    exact hB

/-- Leastness among pre-fixed predicates on the nonempty canonical beliefs. -/
theorem lfpWin_least (P : List S → Prop)
    (closed : ∀ B ∈ allNonemptyBeliefs states, CanWin e states cmds diags P B → P B) :
    ∀ B ∈ lfpWin e states cmds diags, P B := by
  suffices all : ∀ n B, B ∈ lfpLayer e states cmds diags n → P B by exact all _
  intro n
  induction n with
  | zero =>
    intro B h
    obtain ⟨valid,stop⟩ := mem_lfpLayer_zero.mp h
    exact closed B valid (Or.inl stop)
  | succ n ih =>
    intro B h
    obtain ⟨valid,stop | ⟨a,ha,ready,post⟩⟩ := mem_lfpLayer_succ.mp h
    · exact closed B valid (Or.inl stop)
    · exact closed B valid (Or.inr ⟨a,ha,ready,fun o hn => ih _ (post o hn)⟩)

end SourceOracle.Synthesis.Terminal.Progress
