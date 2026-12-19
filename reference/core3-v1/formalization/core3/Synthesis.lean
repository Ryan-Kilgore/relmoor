import Certificate
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Dedup

namespace SourceOracle.Synthesis
open Core3 (Moore)
open scoped List

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]

def canon (states B : List S) : List S :=
  states.filter fun s => decide (s ∈ B)

def allNonemptyBeliefs (states : List S) : List (List S) :=
  (states.dedup.sublists.map (canon states)).filter (! ·.isEmpty)

def ClosedStates (e : Enumeration S A O) (states : List S) (cmds : List A) : Prop :=
  ∀ s ∈ states, ∀ a ∈ cmds, ∀ p ∈ e.successors s a, p.2 ∈ states

private def edges (e : Enumeration S A O) (B : List S) (a : A) : List (O × S) :=
  B.flatMap (fun s => e.successors s a)

private def postFromEdges (states : List S) (row : List (O × S)) (o : O) : List S :=
  canon states ((row.filter fun p => p.1 == o).map Prod.snd)

def postList (e : Enumeration S A O) (states B : List S) (a : A) (o : O) : List S :=
  postFromEdges states (edges e B a) o

def posts (e : Enumeration S A O) (states B : List S) (a : A) : List (List S) :=
  let row := edges e B a
  (row.map Prod.fst).eraseDups.filterMap fun o =>
    let D := postFromEdges states row o
    if D.isEmpty then none else some D

def moveOK (e : Enumeration S A O) (states : List S) (W : List (List S))
    (B : List S) (a : A) : Bool :=
  B.all (fun s => readyTest (e.permitted s a) (e.successors s a)) &&
    (posts e states B a).all fun D => decide (D ∈ W)

def gfpStep (keep : List α → α → Bool) (W : List α) : List α := W.filter (keep W)

def gfpIter (keep : List α → α → Bool) : Nat → List α → List α
  | 0, W => W
  | n + 1, W =>
    let W' := gfpStep keep W
    if W'.length == W.length then W else gfpIter keep n W'

def win (e : Enumeration S A O) (states : List S) (cmds : List A) : List (List S) :=
  let init := allNonemptyBeliefs states
  gfpIter (fun W B => cmds.any (moveOK e states W B)) init.length init

private def reachKeep {X : Type*} [DecidableEq X] (W : List X) (next : X → List X)
    (b0 : X) (U : List X) : X → Bool :=
  let discovered := (W.filter fun B => decide (B ∉ U)).flatMap next
  fun B => decide (B ≠ b0 ∧ B ∉ discovered)

/-- Saturate forward by deleting discovered nodes from the complement. -/
def reachable {X : Type*} [DecidableEq X] (W : List X) (next : X → List X) (b0 : X) : List X :=
  let U := gfpIter (reachKeep W next b0) W.length W
  W.filter fun B => decide (B ∉ U)

structure Result (S A O : Type*) where
  ctl : Moore A O (List S)
  cert : List (S × List S)
  b0 : List S
  reachable : List (List S)

def plan (e : Enumeration S A O) (states : List S) (cmds : List A)
    (W : List (List S)) (b0 : List S) (fallback : A) : Result S A O :=
  let move := fun B => (cmds.find? (moveOK e states W B)).getD fallback
  let ctl : Moore A O (List S) := ⟨move, fun B => postList e states B (move B)⟩
  let R := reachable W (fun B => posts e states B (move B)) b0
  ⟨ctl, R.flatMap (fun B => B.map (fun s => (s, B))), b0, R⟩

def synthesize (e : Enumeration S A O) (states : List S) (cmds : List A)
    (initial : List S) : Option (Result S A O) := do
  let W := win e states cmds
  let b0 := canon states initial
  if b0 ∉ W then none else
    (cmds.find? (moveOK e states W b0)).map (plan e states cmds W b0)

theorem mem_canon {states B : List S} {s : S} :
    s ∈ canon states B ↔ s ∈ states ∧ s ∈ B := by
  simp [canon]

theorem canon_congr {states B C : List S}
    (h : ∀ s ∈ states, s ∈ B ↔ s ∈ C) : canon states B = canon states C :=
  List.filter_congr fun s hs => by simp only [h s hs]

theorem canon_idem (states B : List S) : canon states (canon states B) = canon states B :=
  canon_congr fun _ hs => by simp [mem_canon, hs]

-- The library membership lemma uses classical double-negation elimination.
theorem mem_dedup_decidable {x : S} {xs : List S} : x ∈ xs.dedup ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    cases (inferInstance : Decidable (y ∈ ys.dedup)) with
    | isTrue hy =>
      have skip : (y :: ys).dedup = ys.dedup :=
        List.pwFilter_cons_of_neg (fun h => h y hy rfl)
      rw [skip, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ ih.mp hy) id⟩
    | isFalse hy =>
      have keep : (y :: ys).dedup = y :: ys.dedup :=
        List.pwFilter_cons_of_pos (fun z hz eq => hy (eq.symm ▸ hz))
      simp only [keep, List.mem_cons, ih]

theorem mem_allNonemptyBeliefs {states B : List S} :
    B ∈ allNonemptyBeliefs states ↔ canon states B = B ∧ B ≠ [] := by
  simp only [allNonemptyBeliefs, List.mem_filter, List.mem_map, List.mem_sublists,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨C, _, rfl⟩, h⟩
    exact ⟨canon_idem _ _, h⟩
  · rintro ⟨hc, hn⟩
    refine ⟨⟨canon states.dedup B, List.filter_sublist, ?_⟩, hn⟩
    exact (canon_congr (C := B) (fun s hs => by
      simp only [mem_canon, mem_dedup_decidable, hs, true_and])).trans hc

theorem mem_postList {e : Enumeration S A O} {states B : List S} {a o t} :
    t ∈ postList e states B a o ↔
      t ∈ states ∧ ∃ s ∈ B, (o,t) ∈ e.successors s a := by
  simp only [postList, postFromEdges, mem_canon, edges, List.mem_map, List.mem_filter, List.mem_flatMap,
    beq_iff_eq]
  constructor
  · rintro ⟨ht, ⟨⟨r,u⟩, ⟨⟨s, hs, edge⟩, hr⟩, hu⟩⟩
    change r = o at hr
    change u = t at hu
    subst r u
    exact ⟨ht, s, hs, edge⟩
  · rintro ⟨ht, s, hs, edge⟩
    exact ⟨ht, ⟨(o,t), ⟨⟨s, hs, edge⟩, rfl⟩, rfl⟩⟩

theorem postList_canonical (e : Enumeration S A O) (states B : List S) (a : A) (o : O) :
    canon states (postList e states B a o) = postList e states B a o :=
  canon_idem states _

theorem mem_posts {e : Enumeration S A O} {states B D : List S} {a} :
    D ∈ posts e states B a ↔ ∃ o, D = postList e states B a o ∧ D ≠ [] := by
  simp only [posts, List.mem_filterMap, List.mem_eraseDups]
  constructor
  · rintro ⟨o, _, h⟩
    change (if (postList e states B a o).isEmpty then none else some _) = _ at h
    split at h
    · cases h
    · next hn =>
      cases h
      exact ⟨o, rfl, fun eq => hn (List.isEmpty_iff.mpr eq)⟩
  · rintro ⟨o, rfl, h⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨_, s, hs, edge⟩ := mem_postList.mp ht
    refine ⟨o, List.mem_map.mpr ⟨(o,t), List.mem_flatMap.mpr ⟨s, hs, edge⟩, rfl⟩, ?_⟩
    change (if (postList e states B a o).isEmpty then none else some _) = _
    rw [List.isEmpty_eq_false_iff.mpr h]
    rfl

theorem moveOK_iff {e : Enumeration S A O} {states B : List S} {W : List (List S)} {a} :
    moveOK e states W B a = true ↔
      (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
      ∀ o, postList e states B a o ≠ [] → postList e states B a o ∈ W := by
  simp only [moveOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ =>
    ⟨fun h o hn => h _ (mem_posts.mpr ⟨o, rfl, hn⟩),
      fun h D hd => by obtain ⟨o, rfl, hn⟩ := mem_posts.mp hd; exact h o hn⟩

theorem gfpIter_fix (keep : List α → α → Bool) (W : List α) (n : Nat)
    (bound : W.length ≤ n) :
    gfpStep keep (gfpIter keep n W) = gfpIter keep n W := by
  induction n generalizing W with
  | zero =>
    have hw := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound)
    subst W
    rfl
  | succ n ih =>
    have sub : gfpStep keep W <+ W := List.filter_sublist
    rw [gfpIter]
    split
    next h => exact sub.eq_of_length (beq_iff_eq.mp h)
    next h =>
      have ne : (gfpStep keep W).length ≠ W.length := fun eq => h (beq_iff_eq.mpr eq)
      exact ih _ (Nat.le_of_lt_succ ((Nat.lt_of_le_of_ne sub.length_le ne).trans_le bound))

theorem gfpIter_invariant (keep : List α → α → Bool) (P : List α → Prop)
    (step : ∀ U, P U → P (gfpStep keep U)) (n : Nat) (W : List α) (h : P W) :
    P (gfpIter keep n W) := by
  induction n generalizing W with
  | zero => exact h
  | succ n ih =>
    rw [gfpIter]
    split
    · exact h
    · exact ih _ (step _ h)

theorem gfpIter_sublist (keep : List α → α → Bool) (n : Nat) (W : List α) :
    gfpIter keep n W <+ W :=
  gfpIter_invariant keep (· <+ W) (fun _ h => List.filter_sublist.trans h) n W (List.Sublist.refl W)

theorem win_sublist (e : Enumeration S A O) (states : List S) (cmds : List A) :
    win e states cmds <+ allNonemptyBeliefs states := gfpIter_sublist ..

theorem win_moves {e : Enumeration S A O} {states : List S} {cmds : List A} {B}
    (h : B ∈ win e states cmds) :
    ∃ a ∈ cmds, moveOK e states (win e states cmds) B a = true := by
  have fix := gfpIter_fix (fun W B => cmds.any (moveOK e states W B))
    (allNonemptyBeliefs states) _ (Nat.le_refl _)
  change gfpStep _ (win e states cmds) = win e states cmds at fix
  rw [← fix] at h
  exact List.any_eq_true.mp (List.mem_filter.mp h).2

private theorem findMove {e : Enumeration S A O} {states : List S} {cmds : List A} {B}
    (h : B ∈ win e states cmds) :
    ∃ a, cmds.find? (moveOK e states (win e states cmds) B) = some a := by
  obtain ⟨a, ha, ok⟩ := win_moves h
  cases hf : cmds.find? (moveOK e states (win e states cmds) B) with
  | none => exact False.elim (List.find?_eq_none.mp hf a ha ok)
  | some a => exact ⟨a, rfl⟩

theorem synthesize_some_iff {e : Enumeration S A O} {states : List S} {cmds : List A}
    {initial : List S} :
    (∃ r, synthesize e states cmds initial = some r) ↔
      canon states initial ∈ win e states cmds := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases h : canon states initial ∈ win e states cmds
    · exact h
    · simp [synthesize, h] at hr
  · intro h
    obtain ⟨a, ha⟩ := findMove h
    exact ⟨plan e states cmds (win e states cmds) (canon states initial) a,
      by simp [synthesize, h, ha]⟩

inductive Reaches {X : Type*} (W : List X) (next : X → List X) (b0 : X) : X → Prop where
  | start : b0 ∈ W → Reaches W next b0 b0
  | step {B D} : Reaches W next b0 B → D ∈ W → D ∈ next B → Reaches W next b0 D

private theorem stay_iff {X : Type*} [DecidableEq X] {W U : List X}
    {next : X → List X} {b0 D} :
    reachKeep W next b0 U D = true ↔
      D ≠ b0 ∧ ¬ ∃ B, (B ∈ W ∧ B ∉ U) ∧ D ∈ next B := by
  simp only [reachKeep, decide_eq_true_eq, List.mem_flatMap, List.mem_filter]

theorem mem_reachable {X : Type*} [DecidableEq X] {W : List X} {next : X → List X} {b0 D} :
    D ∈ reachable W next b0 ↔ Reaches W next b0 D := by
  let keep := reachKeep W next b0
  let U := gfpIter keep W.length W
  have fix : gfpStep keep U = U := gfpIter_fix _ _ _ (Nat.le_refl _)
  have stay {B} (h : B ∈ U) := (List.mem_filter.mp (fix.symm ▸ h)).2
  change D ∈ W.filter (fun B => decide (B ∉ U)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · have inv : ∀ B ∈ W, B ∉ U → Reaches W next b0 B := by
      apply gfpIter_invariant keep (fun V => ∀ B ∈ W, B ∉ V → Reaches W next b0 B)
      · intro V ih B hW hV'
        by_cases hV : B ∈ V
        · by_cases h0 : B = b0
          · subst B; exact .start hW
          · let preds := W.filter (fun C => decide (C ∉ V))
            by_cases hp : B ∈ preds.flatMap next
            · obtain ⟨C, hc, edge⟩ := List.mem_flatMap.mp hp
              have ⟨hcW, hcV⟩ := List.mem_filter.mp hc
              exact .step (ih C hcW (of_decide_eq_true hcV)) hW edge
            · exact False.elim (hV' (List.mem_filter.mpr ⟨hV, decide_eq_true ⟨h0,hp⟩⟩))
        · exact ih B hW hV
      · exact fun B hW hn => (hn hW).elim
    exact fun ⟨hW, hU⟩ => inv D hW hU
  · intro hr
    induction hr with
    | start h => exact ⟨h, fun hs => (stay_iff.mp (stay hs)).1 rfl⟩
    | step _ hD edge ih => exact ⟨hD, fun hs => (stay_iff.mp (stay hs)).2 ⟨_, ih, edge⟩⟩

theorem synthesize_invariant {e : Enumeration S A O} {states initial : List S} {cmds : List A}
    {r : Result S A O} (closed : ClosedStates e states cmds) (covers : initial ⊆ states)
    (found : synthesize e states cmds initial = some r) :
    CertificateInvariant e r.ctl r.cert ∧ (∀ s ∈ initial, (s,r.b0) ∈ r.cert) ∧
      r.b0 ∈ r.reachable ∧ (∀ s B, (s,B) ∈ r.cert ↔ B ∈ r.reachable ∧ s ∈ B) ∧
      r.b0 ≠ [] ∧ r.reachable <+ win e states cmds := by
  let W := win e states cmds
  let b0 := canon states initial
  have h0 : b0 ∈ W := synthesize_some_iff.mp ⟨r, found⟩
  obtain ⟨a0, ha0⟩ := findMove h0
  have hr : plan e states cmds W b0 a0 = r := by
    simpa [synthesize, h0, ha0, W, b0] using found
  subst r
  let r := plan e states cmds W b0 a0
  let next := fun B => posts e states B (r.ctl.move B)
  have memR {B} : B ∈ r.reachable ↔ Reaches W next b0 B := mem_reachable
  have start : b0 ∈ r.reachable := memR.mpr (.start h0)
  have pair {s B} : (s,B) ∈ r.cert ↔ B ∈ r.reachable ∧ s ∈ B := by
    change (s,B) ∈ r.reachable.flatMap (fun D => D.map (fun t => (t,D))) ↔ _
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨D, hD, t, ht, rfl, rfl⟩
      exact ⟨hD, ht⟩
    · rintro ⟨hB, hs⟩
      exact ⟨B, hB, s, hs, rfl, rfl⟩
  have valid {B} (hB : B ∈ W) : canon states B = B ∧ B ≠ [] :=
    mem_allNonemptyBeliefs.mp ((win_sublist e states cmds).subset hB)
  change CertificateInvariant e r.ctl r.cert ∧ _
  refine ⟨?_, fun s hs => pair.mpr ⟨start, mem_canon.mpr ⟨covers hs, hs⟩⟩,
    start, fun _ _ => pair, (valid h0).2, List.filter_sublist⟩
  intro s B h
  obtain ⟨hB, hs⟩ := pair.mp h
  have hw : B ∈ W := List.mem_of_mem_filter hB
  obtain ⟨a, ha⟩ := findMove hw
  change cmds.find? (moveOK e states W B) = some a at ha
  have hm : r.ctl.move B = a := by simp [r, plan, ha]
  have ok := moveOK_iff.mp (List.find?_some ha)
  refine ⟨hm ▸ ok.1 s hs, ?_⟩
  intro o t edge
  rw [hm] at edge
  have hs' : s ∈ states := (mem_canon.mp ((valid hw).1.symm ▸ hs)).1
  have ht := closed s hs' a (List.mem_of_find?_eq_some ha) (o,t) edge
  have hd : t ∈ postList e states B a o := mem_postList.mpr ⟨ht,s,hs,edge⟩
  have hn : postList e states B a o ≠ [] := List.ne_nil_of_mem hd
  have upd : r.ctl.update B o = postList e states B a o := congrArg (fun a => postList e states B a o) hm
  rw [upd]
  exact pair.mpr ⟨memR.mpr (.step (memR.mp hB) (ok.2 o hn)
    (by unfold next; rw [hm]; exact mem_posts.mpr ⟨o,rfl,hn⟩)), hd⟩

theorem synthesize_sound {e : Enumeration S A O} {states initial : List S} {cmds : List A}
    {r : Result S A O} (closed : ClosedStates e states cmds) (covers : initial ⊆ states)
    (found : synthesize e states cmds initial = some r) :
    certifyInitial e r.ctl r.cert initial r.b0 = true ∧ r.b0 ≠ [] := by
  obtain ⟨inv, start, _, _, hn, _⟩ := synthesize_invariant closed covers found
  exact ⟨certifyInitial_of_invariant inv start, hn⟩

theorem synthesize_safe {src : Source S A O} {e : Enumeration S A O}
    {states initial : List S} {cmds : List A} {r : Result S A O}
    (exactRows : Corresponds src e) (closed : ClosedStates e states cmds)
    (covers : initial ⊆ states) (found : synthesize e states cmds initial = some r) :
    ∀ s ∈ initial, ∀ n, Safe src r.ctl n s r.b0 :=
  certifyInitial_sound exactRows _ _ (synthesize_sound closed covers found).1

theorem win_length_le (e : Enumeration S A O) (states : List S) (cmds : List A) :
    (win e states cmds).length ≤ 2 ^ states.length := by
  apply (win_sublist e states cmds).length_le.trans
  unfold allNonemptyBeliefs
  refine (List.length_filter_le ..).trans ?_
  rw [List.length_map, List.length_sublists]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (List.dedup_sublist states).length_le

end SourceOracle.Synthesis
