import Terminal
import Synthesis

namespace SourceOracle.Synthesis.Terminal
open Core3 (Moore)
open scoped List

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states initial : List S} {cmds : List A} {diags : List D}

abbrev Result (S A O D : Type*) := Synthesis.Result S (Action A D) O

def CanWin (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (P : List S → Prop) (B : List S) : Prop :=
  (∃ d ∈ diags, ∀ s ∈ B, e.terminal s d = true) ∨
  (∃ a ∈ cmds, (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
    ∀ o, postList e.toEnumeration states B a o ≠ [] → P (postList e.toEnumeration states B a o))

def stopOK (e : TermEnum S A O D) (B : List S) (d : D) : Bool :=
  B.all fun s => e.terminal s d

def contOK (e : TermEnum S A O D) (states : List S) (fits : List S → Bool)
    (B : List S) (a : A) : Bool :=
  B.all (fun s => readyTest (e.permitted s a) (e.successors s a)) &&
    (posts e.toEnumeration states B a).all fits

theorem contOK_iff {fits : List S → Bool} {B a} :
    contOK e states fits B a = true ↔
      (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
      ∀ o, postList e.toEnumeration states B a o ≠ [] → fits (postList e.toEnumeration states B a o) = true := by
  simp only [contOK, Bool.and_eq_true, List.all_eq_true]
  apply and_congr_right
  intro _
  exact ⟨fun h o hn => h _ (mem_posts.mpr ⟨o,rfl,hn⟩),
    fun h B hB => by obtain ⟨o,rfl,hn⟩ := mem_posts.mp hB; exact h o hn⟩

def keep (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (W : List (List S)) (B : List S) : Bool :=
  diags.any (stopOK e B) || cmds.any (moveOK e.toEnumeration states W B)

theorem keep_iff {W B} : keep e states cmds diags W B = true ↔ CanWin e states cmds diags (· ∈ W) B := by
  simp only [keep, CanWin, Bool.or_eq_true, List.any_eq_true, stopOK, List.all_eq_true, moveOK_iff]

def win (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) : List (List S) :=
  let U := allNonemptyBeliefs states
  gfpIter (keep e states cmds diags) U.length U

theorem win_fix : gfpStep (keep e states cmds diags) (win e states cmds diags) = win e states cmds diags :=
  gfpIter_fix _ _ _ (Nat.le_refl _)

theorem win_sublist (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) :
    win e states cmds diags <+ allNonemptyBeliefs states := gfpIter_sublist ..

theorem win_moves {B} (h : B ∈ win e states cmds diags) :
    CanWin e states cmds diags (· ∈ win e states cmds diags) B :=
  keep_iff.mp (List.mem_filter.mp ((win_fix (e := e) (states := states)
    (cmds := cmds) (diags := diags)).symm ▸ h)).2

theorem win_contains (P : List S → Prop) (base : ∀ B, P B → B ∈ allNonemptyBeliefs states)
    (step : ∀ B, P B → CanWin e states cmds diags P B) : ∀ B, P B → B ∈ win e states cmds diags := by
  apply gfpIter_invariant (keep e states cmds diags) (fun W => ∀ B, P B → B ∈ W) _ _ _ base
  intro W ih B h
  apply List.mem_filter.mpr ⟨ih B h, keep_iff.mpr ?_⟩
  rcases step B h with hstop | ⟨a,ha,ready,post⟩
  · exact Or.inl hstop
  · exact Or.inr ⟨a,ha,ready,fun o hn => ih _ (post o hn)⟩

theorem win_downward {B C : List S} (hB : B ∈ win e states cmds diags)
    (hc : canon states C = C) (live : C ≠ []) (sub : C ⊆ B) : C ∈ win e states cmds diags := by
  let P := fun X => X ∈ allNonemptyBeliefs states ∧ ∃ Y ∈ win e states cmds diags, X ⊆ Y
  apply win_contains P (fun _ h => h.1) _ C ⟨mem_allNonemptyBeliefs.mpr ⟨hc,live⟩, B,hB,sub⟩
  rintro X ⟨_, Y, hY, hsub⟩
  rcases win_moves hY with ⟨d,hd,truth⟩ | ⟨a,ha,ready,post⟩
  · exact Or.inl ⟨d,hd,fun _ hs => truth _ (hsub hs)⟩
  · refine Or.inr ⟨a,ha,fun _ hs => ready _ (hsub hs),fun o hn => ?_⟩
    have inc : postList e.toEnumeration states X a o ⊆ postList e.toEnumeration states Y a o := by
      intro t ht
      obtain ⟨hst,s,hs,edge⟩ := mem_postList.mp ht
      exact mem_postList.mpr ⟨hst,s,hsub hs,edge⟩
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hn⟩,
      _,post o (List.ne_nil_of_mem (inc ht)),inc⟩

/-- Select the first truthful report, otherwise the first safe physical command. -/
def pick (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (fits : List S → Bool) (B : List S) : Option (Action A D) :=
  match diags.find? (stopOK e B) with
  | some d => some (.stop d)
  | none => (cmds.find? (contOK e states fits B)).map Action.cont

theorem pick_exists {fits : List S → Bool} {B}
    (good : CanWin e states cmds diags (fun C => fits C = true) B) :
    ∃ act, pick e states cmds diags fits B = some act := by
  cases hd : diags.find? (stopOK e B) with
  | some d => exact ⟨.stop d, by simp [pick, hd]⟩
  | none =>
    rcases good with ⟨d,h,truth⟩ | ⟨a,ha,ready,post⟩
    · exact False.elim (List.find?_eq_none.mp hd d h (List.all_eq_true.mpr truth))
    · cases ha' : cmds.find? (contOK e states fits B) with
      | some a => exact ⟨.cont a, by simp [pick,hd,ha']⟩
      | none => exact False.elim (List.find?_eq_none.mp ha' a ha (contOK_iff.mpr ⟨ready,post⟩))

theorem pick_spec {fits : List S → Bool} {B act} (h : pick e states cmds diags fits B = some act) :
    match act with
    | .stop d => d ∈ diags ∧ ∀ s ∈ B, e.terminal s d = true
    | .cont a => a ∈ cmds ∧ contOK e states fits B a = true := by
  cases hd : diags.find? (stopOK e B) with
  | some d =>
    simp only [pick, hd, Option.some.injEq] at h
    subst act
    exact ⟨List.mem_of_find?_eq_some hd,
      List.all_eq_true.mp (List.find?_some (p := stopOK e B) hd)⟩
  | none =>
    cases ha : cmds.find? (contOK e states fits B) with
    | none => simp [pick,hd,ha] at h
    | some a =>
      simp only [pick, hd, ha, Option.map_some, Option.some.injEq] at h
      subst act
      exact ⟨List.mem_of_find?_eq_some ha,List.find?_some ha⟩

/-- Exact beliefs use no widening; ceilings supply an overapproximating target map. -/
def advance (widen : Option (List S → List S)) (B : List S) : List S :=
  match widen with | none => B | some f => f B

private def next (e : TermEnum S A O D) (states : List S) (widen : Option (List S → List S))
    (move : List S → Action A D) (B : List S) : List (List S) :=
  match move B with
  | .stop _ => []
  | .cont a =>
    let ps := posts e.toEnumeration states B a
    match widen with | none => ps | some f => ps.map f

def build (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (F : List (List S)) (fits : List S → Bool) (widen : Option (List S → List S))
    (b0 : List S) (fallback : Action A D) : Result S A O D :=
  let move := fun B => (pick e states cmds diags fits B).getD fallback
  let ctl : Moore (Action A D) O (List S) := ⟨move, fun B o => match move B with
    | .stop _ => B
    | .cont a => advance widen (postList e.toEnumeration states B a o)⟩
  let R := reachable F (next e states widen move) b0
  ⟨ctl, R.flatMap (fun B => B.map (fun s => (s,B))), b0, R⟩

theorem build_invariant {F : List (List S)} {fits : List S → Bool} {widen : Option (List S → List S)}
    {b0 : List S} {fallback : Action A D} (closed : ClosedStates e.toEnumeration states cmds)
    (valid : ∀ B ∈ F, B ∈ allNonemptyBeliefs states)
    (good : ∀ B ∈ F, CanWin e states cmds diags (fun C => fits C = true) B)
    (target : ∀ P, P ≠ [] → fits P = true → advance widen P ∈ F ∧ P ⊆ advance widen P)
    (hb0 : b0 ∈ F) (covers : initial ⊆ b0) (live : initial ≠ []) :
    let r := build e states cmds diags F fits widen b0 fallback
    certifyTerminalInitial e r.ctl r.cert initial r.b0 = true := by
  let r := build e states cmds diags F fits widen b0 fallback
  have memR {B} : B ∈ r.reachable ↔ Reaches F (next e states widen r.ctl.move) b0 B := mem_reachable
  have pair {s B} : (s,B) ∈ r.cert ↔ B ∈ r.reachable ∧ s ∈ B := by
    change (s,B) ∈ r.reachable.flatMap (fun D => D.map (fun t => (t,D))) ↔ _
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨_,h,_,k,rfl,rfl⟩ => ⟨h,k⟩, fun ⟨h,k⟩ => ⟨B,h,s,k,rfl,rfl⟩⟩
  apply certifyTerminalInitial_iff.mpr
  refine ⟨live, fun s hs => pair.mpr ⟨memR.mpr (.start hb0),covers hs⟩, ?_⟩
  intro s B hp
  obtain ⟨hR,hs⟩ := pair.mp hp
  have hB : B ∈ F := List.mem_of_mem_filter hR
  obtain ⟨act,ha⟩ := pick_exists (good B hB)
  have hm : r.ctl.move B = act := by simp [r,build,ha]
  have spec := pick_spec ha
  rw [hm]
  cases act with
  | stop d => exact spec.2 s hs
  | cont a =>
    obtain ⟨ready,post⟩ := contOK_iff.mp spec.2
    refine ⟨ready s hs, fun o t edge => ?_⟩
    have hss := (mem_canon.mp ((mem_allNonemptyBeliefs.mp (valid B hB)).1.symm ▸ hs)).1
    have ht := closed s hss a spec.1 (o,t) edge
    let P := postList e.toEnumeration states B a o
    have hp : t ∈ P := mem_postList.mpr ⟨ht,s,hs,edge⟩
    have hn := List.ne_nil_of_mem hp
    obtain ⟨inF,sub⟩ := target P hn (post o hn)
    have upd : r.ctl.update B o = advance widen P := by
      change (match r.ctl.move B with | .stop _ => B | .cont a => advance widen (postList e.toEnumeration states B a o)) = _
      rw [hm]
    have nxt : advance widen P ∈ next e states widen r.ctl.move B := by
      unfold next
      rw [hm]
      have hP : P ∈ posts e.toEnumeration states B a := mem_posts.mpr ⟨o,rfl,hn⟩
      cases widen with
      | none => exact hP
      | some f => exact List.mem_map.mpr ⟨P,hP,rfl⟩
    rw [upd]
    exact pair.mpr ⟨memR.mpr (.step (memR.mp hR) inF nxt),sub hp⟩

def synthesize (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (initial : List S) : Option (Result S A O D) :=
  let W := win e states cmds diags
  let b0 := canon states initial
  if b0 ∉ W then none else
    (pick e states cmds diags (fun B => decide (B ∈ W)) b0).map
      (build e states cmds diags W (fun B => decide (B ∈ W)) none b0)

private theorem explicit_good {B} (h : B ∈ win e states cmds diags) :
    CanWin e states cmds diags (fun C => decide (C ∈ win e states cmds diags) = true) B := by
  simpa only [decide_eq_true_eq] using win_moves h

theorem synthesize_some_iff : (∃ r, synthesize e states cmds diags initial = some r) ↔
    canon states initial ∈ win e states cmds diags := by
  constructor
  · rintro ⟨r,hr⟩
    by_cases h : canon states initial ∈ win e states cmds diags
    · exact h
    · simp [synthesize,h] at hr
  · intro h
    obtain ⟨act,ha⟩ := pick_exists (explicit_good h)
    let W := win e states cmds diags
    exact ⟨build e states cmds diags W (fun C => decide (C ∈ W)) none (canon states initial) act,
      by simp [synthesize,W,h,ha]⟩

theorem synthesize_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) (covers : initial ⊆ states)
    {r : Result S A O D} (found : synthesize e states cmds diags initial = some r) :
    certifyTerminalInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, TerminalSafe src r.ctl n s r.b0 := by
  have h := synthesize_some_iff.mp ⟨r,found⟩
  obtain ⟨a,ha⟩ := pick_exists (explicit_good h)
  have notLost : ¬ (canon states initial ∉ win e states cmds diags) := fun hn => hn h
  simp only [synthesize, ite_eq_right notLost, ha, Option.map_some, Option.some.injEq] at found
  subst r
  have live : initial ≠ [] := fun eq => (mem_allNonemptyBeliefs.mp ((win_sublist ..).subset h)).2
    (by simp [canon,eq])
  have pass := build_invariant closed (fun _ h => (win_sublist ..).subset h) (fun _ => explicit_good)
    (widen := none) (fallback := a) (fun _ _ hp => ⟨of_decide_eq_true hp,List.Subset.refl _⟩)
    h (fun _ hs => mem_canon.mpr ⟨covers hs,hs⟩) live
  exact ⟨pass,certifyTerminalInitial_sound rows pass⟩

theorem synthesize_complete {src : TermSource S A O D} (rows : TermCorresponds src e)
    (_closed : ClosedStates e.toEnumeration states cmds) {M : Type*} (ctl : Moore (Action A D) O M)
    (menu : ∀ m, match ctl.move m with | .cont a => a ∈ cmds | .stop d => d ∈ diags)
    (m0 : M) (live : initial ≠ []) (covers : initial ⊆ states)
    (safe : ∀ s ∈ initial, ∀ n, TerminalSafe src ctl n s m0) :
    ∃ r, synthesize e states cmds diags initial = some r := by
  apply synthesize_some_iff.mpr
  let P := fun B => B ∈ allNonemptyBeliefs states ∧ ∃ m, ∀ s ∈ B, ∀ n, TerminalSafe src ctl n s m
  apply win_contains P (fun _ h => h.1)
  · rintro B ⟨_,m,hs⟩
    have atHere (s) (h : s ∈ B) := hs s h 0 s m (.here 0 s m)
    have hm := menu m
    cases eq : ctl.move m with
    | stop d =>
      rw [eq] at hm
      exact Or.inl ⟨d,hm,fun s h => (rows.2 s d).mpr (by simpa only [eq] using atHere s h)⟩
    | cont a =>
      rw [eq] at hm
      refine Or.inr ⟨a,hm,fun s h => (readyTest_iff rows.1 s a).mpr
        (by simpa only [eq] using atHere s h),?_⟩
      intro o hn
      refine ⟨mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hn⟩, ctl.update m o, ?_⟩
      intro t ht n z q path
      obtain ⟨_,s,h,edge⟩ := mem_postList.mp ht
      exact hs s h (n+1) z q (.next eq ((rows.1.1 ..).mp edge) path)
  · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
    have h : s ∈ canon states initial := mem_canon.mpr ⟨covers hs,hs⟩
    exact ⟨mem_allNonemptyBeliefs.mpr ⟨canon_idem ..,List.ne_nil_of_mem h⟩,
      m0,fun s h => safe s (mem_canon.mp h).2⟩

@[simp] theorem win_nil (e : TermEnum S A O D) (states : List S) (cmds : List A) :
    win e states cmds [] = Synthesis.win e.toEnumeration states cmds := rfl

/-- Even the selected move, updates and ordered certificate agree when stopping is absent. -/
theorem synthesize_nil (e : TermEnum S A O D) (states : List S) (cmds : List A) (initial : List S) :
    synthesize e states cmds [] initial = (Synthesis.synthesize e.toEnumeration states cmds initial).map
      (fun r => ⟨r.ctl.map Action.cont (fun _ o => o),r.cert,r.b0,r.reachable⟩) := by
  let W := Synthesis.win e.toEnumeration states cmds
  let B := canon states initial
  change (if B ∉ W then none else (pick e states cmds [] (fun X => decide (X ∈ W)) B).map
    (build e states cmds [] W (fun X => decide (X ∈ W)) none B)) =
    (if B ∉ W then none else (cmds.find? (moveOK e.toEnumeration states W B)).map
    (plan e.toEnumeration states cmds W B)).map _
  split
  · rfl
  · have pick_nil (X : List S) : pick e states cmds [] (fun X => decide (X ∈ W)) X =
        (cmds.find? (moveOK e.toEnumeration states W X)).map Action.cont := rfl
    rw [pick_nil]
    cases ha : cmds.find? (moveOK e.toEnumeration states W B) with
    | none => rfl
    | some a =>
      have hm (X : List S) : (pick e states cmds [] (fun X => decide (X ∈ W)) X).getD (.cont a) =
          .cont ((cmds.find? (moveOK e.toEnumeration states W X)).getD a) := by
        rw [pick_nil]
        cases cmds.find? (moveOK e.toEnumeration states W X) <;> rfl
      simp only [Option.map_some, build, plan, Moore.map]
      simp only [hm, advance]
      rfl

end SourceOracle.Synthesis.Terminal
