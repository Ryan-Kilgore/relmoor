import Antichain

namespace SourceOracle.Synthesis.Antichain
open Core3 (Moore)

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]
variable {e : Enumeration S A O} {states initial : List S} {cmds : List A}

def findCover (F : List (List S)) (B : List S) : Option (List S) :=
  F.find? fun C => B.all fun s => decide (s ∈ C)

theorem findCover_some {F : List (List S)} {B C : List S} (h : findCover F B = some C) :
    C ∈ F ∧ B ⊆ C := by
  change F.find? (fun C => B.all fun s => decide (s ∈ C)) = some C at h
  have ok := List.find?_some (p := fun C : List S => B.all fun s => decide (s ∈ C)) h
  exact ⟨List.mem_of_find?_eq_some h, fun _ hs => of_decide_eq_true (List.all_eq_true.mp ok _ hs)⟩

theorem findCover_exists {F : List (List S)} {B : List S} (h : dominatedBy F B = true) :
    ∃ C, findCover F B = some C := by
  cases hc : findCover F B with
  | some C => exact ⟨C,rfl⟩
  | none =>
    obtain ⟨C, hC, sub⟩ := dominatedBy_iff.mp h
    exact False.elim (List.find?_eq_none.mp hc C hC (List.all_eq_true.mpr fun _ hs => decide_eq_true (sub hs)))

private def nextCover (e : Enumeration S A O) (states : List S) (F : List (List S))
    (B : List S) (a : A) (o : O) : Option (List S) :=
  let D := postList e states B a o
  if D.isEmpty then none else findCover F D

private def moveCovered (e : Enumeration S A O) (states : List S) (F : List (List S))
    (B : List S) (a : A) : Bool :=
  B.all (fun s => readyTest (e.permitted s a) (e.successors s a)) &&
    (obsOf e B a).all fun o =>
      let D := postList e states B a o
      D.isEmpty || dominatedBy F D

private theorem moveCovered_iff {F : List (List S)} {B : List S} {a : A} :
    moveCovered e states F B a = true ↔
      (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
      ∀ o, postList e states B a o ≠ [] → dominatedBy F (postList e states B a o) = true := by
  simp only [moveCovered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hall o hn
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨_, s, hs, edge⟩ := mem_postList.mp ht
    exact (hall o (mem_obsOf.mpr ⟨s,hs,t,edge⟩)).resolve_left hn
  · intro hall o _
    by_cases h : postList e states B a o = []
    · exact Or.inl h
    · exact Or.inr (hall o h)

/-- A finite family may overapproximate exact posteriors. All modes choose
one command uniformly and one containing ceiling for each producible report. -/
def Profile (e : Enumeration S A O) (states : List S) (cmds : List A) (F : List (List S)) : Prop :=
  (∀ B ∈ F, B ∈ allNonemptyBeliefs states) ∧ ∀ B ∈ F, ∃ a ∈ cmds,
    (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
    ∀ o, postList e states B a o ≠ [] → dominatedBy F (postList e states B a o) = true

private theorem pickMove {F : List (List S)} (good : Profile e states cmds F) {B : List S}
    (hB : B ∈ F) : ∃ a, cmds.find? (moveCovered e states F B) = some a := by
  obtain ⟨a, ha, ok⟩ := good.2 B hB
  cases h : cmds.find? (moveCovered e states F B) with
  | some a => exact ⟨a,rfl⟩
  | none => exact False.elim (List.find?_eq_none.mp h a ha (moveCovered_iff.mpr ok))

private def build (e : Enumeration S A O) (states : List S) (cmds : List A)
    (F : List (List S)) (b0 : List S) (fallback : A) : Result S A O :=
  let move := fun B => (cmds.find? (moveCovered e states F B)).getD fallback
  let ctl : Moore A O (List S) := ⟨move, fun B o => (nextCover e states F B (move B) o).getD b0⟩
  let R := reachable F (fun B => (obsOf e B (move B)).filterMap (nextCover e states F B (move B))) b0
  ⟨ctl, R.flatMap (fun B => B.map (fun s => (s,B))), b0, R⟩

/-- Extract directly from the ceilings, not by expanding their downset. -/
def realize (e : Enumeration S A O) (states : List S) (cmds : List A) (F : List (List S))
    (initial : List S) : Option (Result S A O) :=
  if initial.isEmpty then none
  else (findCover F initial).bind fun b0 =>
    (cmds.find? (moveCovered e states F b0)).map (build e states cmds F b0)

theorem realize_some_iff {F : List (List S)} (good : Profile e states cmds F) :
    (∃ r, realize e states cmds F initial = some r) ↔
      initial ≠ [] ∧ dominatedBy F initial = true := by
  by_cases hn : initial = []
  · simp [realize, hn]
  have he : initial.isEmpty = false := List.isEmpty_eq_false_iff.mpr hn
  constructor
  · rintro ⟨r, h⟩
    cases hf : findCover F initial with
    | none => simp [realize, he, hf] at h
    | some B =>
      obtain ⟨hB, hs⟩ := findCover_some hf
      exact ⟨hn,dominatedBy_iff.mpr ⟨B,hB,hs⟩⟩
  · rintro ⟨_, hd⟩
    obtain ⟨B,hB⟩ := findCover_exists hd
    obtain ⟨a,ha⟩ := pickMove good (findCover_some hB).1
    exact ⟨build e states cmds F B a, by simp [realize, he, hB, ha]⟩

theorem realize_invariant {F : List (List S)} (good : Profile e states cmds F)
    (closed : ClosedStates e states cmds) {r : Result S A O}
    (found : realize e states cmds F initial = some r) :
    CertificateInvariant e r.ctl r.cert ∧ (∀ s ∈ initial, (s,r.b0) ∈ r.cert) ∧
      r.b0 ∈ r.reachable ∧ (∀ s B, (s,B) ∈ r.cert → B ∈ r.reachable) ∧
      List.Sublist r.reachable F := by
  have live := ((realize_some_iff good).mp ⟨r,found⟩).1
  have he := List.isEmpty_eq_false_iff.mpr live
  obtain ⟨b0,hb0⟩ := findCover_exists ((realize_some_iff good).mp ⟨r,found⟩).2
  obtain ⟨hb, covers⟩ := findCover_some hb0
  obtain ⟨a0,ha0⟩ := pickMove good hb
  have eq : build e states cmds F b0 a0 = r := by simpa [realize, he, hb0, ha0] using found
  subst r
  let r := build e states cmds F b0 a0
  let next := fun B => (obsOf e B (r.ctl.move B)).filterMap (nextCover e states F B (r.ctl.move B))
  have memR {B} : B ∈ r.reachable ↔ Reaches F next b0 B := mem_reachable
  have sub : r.reachable ⊆ F := fun _ h => List.mem_of_mem_filter h
  have pair {s B} : (s,B) ∈ r.cert ↔ B ∈ r.reachable ∧ s ∈ B := by
    change (s,B) ∈ r.reachable.flatMap (fun D => D.map (fun t => (t,D))) ↔ _
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨_, hd, _, ht, rfl, rfl⟩ => ⟨hd,ht⟩, fun ⟨hB, hs⟩ => ⟨B,hB,s,hs,rfl,rfl⟩⟩
  have start := memR.mpr (.start hb)
  refine ⟨?_, fun _ hs => pair.mpr ⟨start,covers hs⟩, start,
    fun _ _ h => (pair.mp h).1, List.filter_sublist⟩
  intro s B hp
  obtain ⟨hR,hs⟩ := pair.mp hp
  have hB := sub hR
  obtain ⟨a,ha⟩ := pickMove good hB
  have hm : r.ctl.move B = a := by simp [r, build, ha]
  obtain ⟨ready, post⟩ := moveCovered_iff.mp (List.find?_some ha)
  refine ⟨by rw [hm]; exact ready s hs, ?_⟩
  intro o t edge
  rw [hm] at edge
  have hs' := (mem_canon.mp ((mem_allNonemptyBeliefs.mp (good.1 B hB)).1.symm ▸ hs)).1
  have ht := closed s hs' a (List.mem_of_find?_eq_some ha) (o,t) edge
  have hd := (mem_postList (e := e) (states := states)).mpr ⟨ht,s,hs,edge⟩
  have nonempty := List.ne_nil_of_mem hd
  obtain ⟨D,hD⟩ := findCover_exists (post o nonempty)
  obtain ⟨inF, contains⟩ := findCover_some hD
  have hnext : nextCover e states F B a o = some D := by
    simp [nextCover, List.isEmpty_eq_false_iff.mpr nonempty, hD]
  have hu : r.ctl.update B o = D := by
    change (nextCover e states F B (r.ctl.move B) o).getD b0 = D
    rw [hm, hnext]
    rfl
  rw [hu]
  apply pair.mpr
  refine ⟨memR.mpr (.step (memR.mp hR) inF ?_), contains hd⟩
  unfold next
  rw [hm]
  exact List.mem_filterMap.mpr ⟨o,mem_obsOf.mpr ⟨s,hs,t,edge⟩,hnext⟩

theorem realize_sound {src : Source S A O} (rows : Corresponds src e) {F : List (List S)}
    (good : Profile e states cmds F) (closed : ClosedStates e states cmds) {r : Result S A O}
    (found : realize e states cmds F initial = some r) :
    certifyInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, Safe src r.ctl n s r.b0 := by
  obtain ⟨inv, start, _⟩ := realize_invariant good closed found
  have passed := certifyInitial_of_invariant inv start
  exact ⟨passed, certifyInitial_sound rows _ _ passed⟩

def solve (e : Enumeration S A O) (states : List S) (cmds : List A) (initial : List S) :
    Option (Result S A O) := realize e states cmds (winning e states cmds) initial

theorem profile_winning (closed : ClosedStates e states cmds) :
    Profile e states cmds (winning e states cmds) :=
  ⟨fun _ => winning_valid closed, fun _ => winning_closed closed⟩

theorem solve_iff (closed : ClosedStates e states cmds) (covers : initial ⊆ states) :
    (∃ r, solve e states cmds initial = some r) ↔ canon states initial ∈ win e states cmds := by
  rw [solve, realize_some_iff (profile_winning closed)]
  have sub : initial ⊆ canon states initial := fun _ h => mem_canon.mpr ⟨covers h,h⟩
  have back : canon states initial ⊆ initial := fun _ h => (mem_canon.mp h).2
  constructor
  · rintro ⟨hn,dom⟩
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ hn
    have valid := mem_allNonemptyBeliefs.mpr ⟨canon_idem states initial,List.ne_nil_of_mem (sub hs)⟩
    obtain ⟨B,hB,hsub⟩ := dominatedBy_iff.mp dom
    exact (winning_iff closed valid).mp (dominatedBy_iff.mpr ⟨B,hB,List.Subset.trans back hsub⟩)
  · intro h
    have valid := (win_sublist e states cmds).subset h
    have hn : initial ≠ [] := fun eq => (mem_allNonemptyBeliefs.mp valid).2 (by simp [canon, eq])
    obtain ⟨B,hB,hsub⟩ := dominatedBy_iff.mp ((winning_iff closed valid).mpr h)
    exact ⟨hn,dominatedBy_iff.mpr ⟨B,hB,List.Subset.trans sub hsub⟩⟩

theorem solve_sound {src : Source S A O} (rows : Corresponds src e) (closed : ClosedStates e states cmds)
    {r : Result S A O} (found : solve e states cmds initial = some r) :
    certifyInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, Safe src r.ctl n s r.b0 :=
  realize_sound rows (profile_winning closed) closed found

theorem solve_complete {src : Source S A O} (rows : Corresponds src e)
    (closed : ClosedStates e states cmds) {M : Type*} (ctl : Moore A O M)
    (menu : ∀ m, ctl.move m ∈ cmds) (m0 : M) (live : initial ≠ []) (covers : initial ⊆ states)
    (safe : ∀ s ∈ initial, ∀ n, Safe src ctl n s m0) :
    ∃ r, solve e states cmds initial = some r :=
  (solve_iff closed covers).mpr (win_of_safe rows closed ctl menu m0 live covers safe)

end SourceOracle.Synthesis.Antichain
