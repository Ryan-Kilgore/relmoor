import Progress
import TerminalSynthesis

namespace SourceOracle.Synthesis.Terminal.Progress
open Core3 (Moore)

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states initial : List S} {cmds : List A} {diags : List D}

/-- Progress results retain the Phase 3 controller, reachable modes and certificate,
with a natural ranking on the same memory carrier. -/
structure RankedResult (S A O D : Type*) extends Result S A O D where
  rank : List S → Nat

/-- Exact lists select the posterior itself; antichains select a containing ceiling.
Both selectors must succeed on a listed mode. -/
structure LayerCover (S : Type*) where
  fits : List (List S) → List S → Bool
  choose : List (List S) → List S → Option (List S)
  sound : ∀ {F B C}, choose F B = some C → C ∈ F ∧ B ⊆ C
  complete : ∀ {F B}, fits F B = true → ∃ C, choose F B = some C
  self : ∀ {F B}, B ∈ F → fits F B = true

/-- A chronological layer presentation, with executable membership supplied by `cover`. -/
structure LayerProfile (e : TermEnum S A O D) (states : List S) (cmds : List A)
    (diags : List D) (cover : LayerCover S) (layers : List (List (List S))) : Prop where
  valid : ∀ F ∈ layers, ∀ B ∈ F, B ∈ allNonemptyBeliefs states
  zero : ∀ {F B}, layers[0]? = some F → B ∈ allNonemptyBeliefs states →
    cover.fits F B = true → ∃ d ∈ diags, ∀ s ∈ B, e.terminal s d = true
  succ : ∀ {i G F B}, layers[i]? = some G → layers[i+1]? = some F →
    B ∈ allNonemptyBeliefs states → cover.fits F B = true →
    CanWin e states cmds diags (fun C => cover.fits G C = true) B

def firstLayer (cover : LayerCover S) (layers : List (List (List S))) (B : List S) : Nat :=
  layers.findIdx (fun F => cover.fits F B)

private def previous (layers : List (List (List S))) : Nat → Option (List (List S))
  | 0 => none
  | i+1 => layers[i]?

private def fitsPrevious (cover : LayerCover S) (layers : List (List (List S))) (B : List S) :
    List S → Bool := fun P =>
  match previous layers (firstLayer cover layers B) with
  | none => false
  | some G => cover.fits G P
private def pickRanked (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (cover : LayerCover S) (layers : List (List (List S))) (B : List S) : Option (Action A D) :=
  pick e states cmds diags (fitsPrevious cover layers B) B

private def advanceRanked (cover : LayerCover S) (layers : List (List (List S))) (B P : List S) : List S :=
  match previous layers (firstLayer cover layers B) with
  | none => B
  | some G => (cover.choose G P).getD B

private def movesOf (e : TermEnum S A O D) (states : List S) (cover : LayerCover S)
    (layers : List (List (List S))) (move : List S → Action A D) (B : List S) : List (List S) :=
  match move B with
  | .stop _ => []
  | .cont a => (posts e.toEnumeration states B a).map (advanceRanked cover layers B)

private def buildRanked (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (cover : LayerCover S) (layers : List (List (List S))) (b0 : List S) (fallback : Action A D) :
    RankedResult S A O D :=
  let move := fun B => (pickRanked e states cmds diags cover layers B).getD fallback
  let ctl : Moore (Action A D) O (List S) := ⟨move, fun B o => match move B with
    | .stop _ => B
    | .cont a => advanceRanked cover layers B (postList e.toEnumeration states B a o)⟩
  let R := reachable layers.flatten.dedup (movesOf e states cover layers move) b0
  ⟨⟨ctl, R.flatMap (fun B => B.map (fun s => (s,B))), b0, R⟩, firstLayer cover layers⟩

def realizeRanked (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (cover : LayerCover S) (layers : List (List (List S))) (b0 : List S) : Option (RankedResult S A O D) :=
  (pickRanked e states cmds diags cover layers b0).map (buildRanked e states cmds diags cover layers b0)

omit [DecidableEq S] in
private theorem firstLayer_le {cover : LayerCover S} {layers : List (List (List S))} {B G i}
    (hG : layers[i]? = some G) (fits : cover.fits G B = true) : firstLayer cover layers B ≤ i := by
  induction layers generalizing i with
  | nil => simp at hG
  | cons F rest ih =>
    rw [firstLayer,List.findIdx_cons]
    split
    · exact Nat.zero_le _
    · rename_i no
      cases i with
      | zero =>
        obtain rfl := Option.some.inj hG
        exact False.elim (no fits)
      | succ i => exact Nat.succ_le_succ (ih hG)

private theorem pickRanked_exists {cover : LayerCover S} {layers : List (List (List S))}
    (p : LayerProfile e states cmds diags cover layers) {B} (hB : B ∈ layers.flatten) :
    ∃ act, pickRanked e states cmds diags cover layers B = some act := by
  obtain ⟨F,hF,hBF⟩ := List.mem_flatten.mp hB
  have valid := p.valid F hF B hBF
  have h : firstLayer cover layers B < layers.length :=
    List.findIdx_lt_length_of_exists ⟨F,hF,cover.self hBF⟩
  obtain ⟨G,hG,hfit⟩ : ∃ G, layers[firstLayer cover layers B]? = some G ∧
      cover.fits G B = true :=
    ⟨_,List.getElem?_eq_getElem h,List.findIdx_getElem (p := fun F => cover.fits F B) (w := h)⟩
  apply pick_exists
  cases hr : firstLayer cover layers B with
  | zero =>
    exact Or.inl (p.zero (hr ▸ hG) valid hfit)
  | succ i =>
    have hs : i+1 < layers.length := hr ▸ h
    have hi := (Nat.lt_succ_self i).trans hs
    simpa only [fitsPrevious,hr,previous,List.getElem?_eq_getElem hi] using
      p.succ (List.getElem?_eq_getElem hi) (hr ▸ hG) valid hfit

private theorem pickRanked_spec {cover : LayerCover S} {layers : List (List (List S))} {B act}
    (h : pickRanked e states cmds diags cover layers B = some act) :
    match act with
    | .stop d => d ∈ diags ∧ ∀ s ∈ B, e.terminal s d = true
    | .cont a => a ∈ cmds ∧ contOK e states (fitsPrevious cover layers B) B a = true := by
  cases act <;> exact pick_spec h

omit [DecidableEq S] in
private theorem advanceRanked_spec {cover : LayerCover S} {layers : List (List (List S))} {B P}
    (h : fitsPrevious cover layers B P = true) :
    let C := advanceRanked cover layers B P
    C ∈ layers.flatten ∧ P ⊆ C ∧ firstLayer cover layers C < firstLayer cover layers B := by
  cases hr : firstLayer cover layers B with
  | zero => simp [fitsPrevious,hr,previous] at h
  | succ i =>
    cases hg : layers[i]? with
    | none => simp [fitsPrevious,hr,previous,hg] at h
    | some G =>
      have hfit : cover.fits G P = true := by simpa only [fitsPrevious,hr,previous,hg] using h
      obtain ⟨C,hC⟩ := cover.complete hfit
      obtain ⟨inG,sub⟩ := cover.sound hC
      have hm := List.mem_iff_getElem?.mpr ⟨i,hg⟩
      have le := firstLayer_le hg (cover.self inG)
      simpa only [advanceRanked,hr,previous,hg,hC,Option.getD_some] using
        And.intro (List.mem_flatten.mpr ⟨G,hm,inG⟩) (And.intro sub (Nat.lt_succ_of_le le))

theorem realizeRanked_exists {cover : LayerCover S} {layers : List (List (List S))}
    (p : LayerProfile e states cmds diags cover layers) {b0} (hb0 : b0 ∈ layers.flatten) :
    ∃ r, realizeRanked e states cmds diags cover layers b0 = some r := by
  obtain ⟨act,ha⟩ := pickRanked_exists p hb0
  exact ⟨buildRanked e states cmds diags cover layers b0 act, by simp [realizeRanked,ha]⟩

theorem realizeRanked_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {cover : LayerCover S}
    {layers : List (List (List S))} (p : LayerProfile e states cmds diags cover layers)
    {b0} (hb0 : b0 ∈ layers.flatten) (covers : initial ⊆ b0) (live : initial ≠ [])
    {r} (found : realizeRanked e states cmds diags cover layers b0 = some r) :
    certifyRankInitial e r.ctl r.cert r.rank initial r.b0 = true ∧
      ∀ s ∈ initial, ReachesStop src r.ctl (r.rank r.b0) s r.b0 := by
  obtain ⟨act,ha⟩ := pickRanked_exists p hb0
  have eq : buildRanked e states cmds diags cover layers b0 act = r := by
    simpa [realizeRanked,ha] using found
  subst r
  let r := buildRanked e states cmds diags cover layers b0 act
  let F := layers.flatten.dedup
  let next := movesOf e states cover layers r.ctl.move
  have inF {B} : B ∈ F ↔ B ∈ layers.flatten := mem_dedup_decidable
  have memR {B} : B ∈ r.reachable ↔ Reaches F next b0 B := mem_reachable
  have pair {s B} : (s,B) ∈ r.cert ↔ B ∈ r.reachable ∧ s ∈ B := by
    change (s,B) ∈ r.reachable.flatMap (fun D => D.map (fun t => (t,D))) ↔ _
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨_,h,_,k,rfl,rfl⟩ => ⟨h,k⟩, fun ⟨h,k⟩ => ⟨B,h,s,k,rfl,rfl⟩⟩
  have pass : certifyRankInitial e r.ctl r.cert r.rank initial r.b0 = true := by
    apply certifyRankInitial_iff.mpr
    refine ⟨live, fun s hs => pair.mpr ⟨memR.mpr (.start (inF.mpr hb0)),covers hs⟩, ?_⟩
    intro s B hp
    obtain ⟨hR,hs⟩ := pair.mp hp
    have hB : B ∈ layers.flatten := inF.mp (List.mem_of_mem_filter hR)
    obtain ⟨F',hF',hBF'⟩ := List.mem_flatten.mp hB
    have valid := p.valid F' hF' B hBF'
    obtain ⟨move,hm'⟩ := pickRanked_exists p hB
    have hm : r.ctl.move B = move := by simp [r,buildRanked,hm']
    have spec := pickRanked_spec hm'
    rw [hm]
    cases move with
    | stop d => exact spec.2 s hs
    | cont a =>
      obtain ⟨ready,post⟩ := contOK_iff.mp spec.2
      refine ⟨ready s hs, fun o t edge => ?_⟩
      have hss := (mem_canon.mp ((mem_allNonemptyBeliefs.mp valid).1.symm ▸ hs)).1
      have ht := closed s hss a spec.1 (o,t) edge
      let P := postList e.toEnumeration states B a o
      have memP : t ∈ P := mem_postList.mpr ⟨ht,s,hs,edge⟩
      have hn := List.ne_nil_of_mem memP
      obtain ⟨memF,sub,drop⟩ := advanceRanked_spec (post o hn)
      have upd : r.ctl.update B o = advanceRanked cover layers B P := by
        change (match r.ctl.move B with | .stop _ => B | .cont a => advanceRanked cover layers B (postList e.toEnumeration states B a o)) = _
        rw [hm]
      have nxt : advanceRanked cover layers B P ∈ next B := by
        dsimp only [next,movesOf]
        rw [hm]
        exact List.mem_map.mpr ⟨P,mem_posts.mpr ⟨o,rfl,hn⟩,rfl⟩
      rw [upd]
      exact ⟨pair.mpr ⟨memR.mpr (.step (memR.mp hR) (inF.mpr memF) nxt),sub memP⟩,drop⟩
  exact ⟨pass,certifyRankInitial_sound rows pass⟩

def fromLayers (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (cover : LayerCover S) (layers : List (List (List S))) (B : List S) :
    Option (RankedResult S A O D) :=
  if B.isEmpty then none else layers.getLast?.bind fun F =>
    (cover.choose F B).bind (realizeRanked e states cmds diags cover layers)

private theorem last_mem {layers : List F} {W : F} (h : layers.getLast? = some W) : W ∈ layers := by
  obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp h
  exact List.mem_append_right _ List.mem_cons_self

private theorem fromLayers_spec {cover : LayerCover S} {layers : List (List (List S))} {B r}
    (h : fromLayers e states cmds diags cover layers B = some r) :
    B ≠ [] ∧ ∃ F C, layers.getLast? = some F ∧ cover.choose F B = some C ∧
      realizeRanked e states cmds diags cover layers C = some r := by
  by_cases live : B = []
  · simp [fromLayers,live] at h
  · have h' : (layers.getLast?.bind fun F =>
        (cover.choose F B).bind (realizeRanked e states cmds diags cover layers)) = some r := by
      simpa only [fromLayers,List.isEmpty_eq_false_iff.mpr live,Bool.false_eq_true,↓reduceIte] using h
    obtain ⟨F,hF,h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨C,hC,h'⟩ := Option.bind_eq_some_iff.mp h'
    exact ⟨live,F,C,hF,hC,h'⟩

theorem fromLayers_some_iff {cover : LayerCover S} {layers : List (List (List S))} {B W}
    (p : LayerProfile e states cmds diags cover layers) (last : layers.getLast? = some W) :
    (∃ r, fromLayers e states cmds diags cover layers B = some r) ↔
      B ≠ [] ∧ ∃ C, cover.choose W B = some C := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨live,F,C,hF,hC,_⟩ := fromLayers_spec h
    have eq := Option.some.inj (last.symm.trans hF)
    exact ⟨live,C,eq.symm ▸ hC⟩
  · rintro ⟨live,C,hC⟩
    obtain ⟨r,hr⟩ := realizeRanked_exists p
      (List.mem_flatten.mpr ⟨W,last_mem last,(cover.sound hC).1⟩)
    exact ⟨r, by simp [fromLayers,List.isEmpty_eq_false_iff.mpr live,last,hC,hr]⟩

theorem fromLayers_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {cover : LayerCover S}
    {layers : List (List (List S))} (p : LayerProfile e states cmds diags cover layers)
    {B} (covers : initial ⊆ B) (live : initial ≠ []) {r}
    (found : fromLayers e states cmds diags cover layers B = some r) :
    certifyRankInitial e r.ctl r.cert r.rank initial r.b0 = true ∧
      ∀ s ∈ initial, ReachesStop src r.ctl (r.rank r.b0) s r.b0 := by
  obtain ⟨_,F,C,hF,hC,h⟩ := fromLayers_spec found
  obtain ⟨inF,sub⟩ := cover.sound hC
  exact realizeRanked_sound rows closed p (List.mem_flatten.mpr ⟨F,last_mem hF,inF⟩)
    (List.Subset.trans covers sub) live h

end SourceOracle.Synthesis.Terminal.Progress
