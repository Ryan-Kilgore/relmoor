import SynthesisComplete
import OracleArena
import ChoiceBoundary

namespace SourceOracle.Synthesis
open Core3

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]
variable {e : Enumeration S A O} {states : List S} {cmds : List A}

/-- A finite postfixed family of nonempty canonical beliefs. -/
def ClosedFamily (e : Enumeration S A O) (states : List S) (cmds : List A)
    (F : List (List S)) : Prop :=
  (∀ B ∈ F, B ∈ allNonemptyBeliefs states) ∧
  ∀ B ∈ F, ∃ a ∈ cmds, moveOK e states F B a = true

theorem win_closed (e : Enumeration S A O) (states : List S) (cmds : List A) :
    ClosedFamily e states cmds (win e states cmds) :=
  ⟨fun _ h => (win_sublist e states cmds).subset h, fun _ => win_moves⟩

theorem mem_win_iff_closed {B : List S} :
    B ∈ win e states cmds ↔ ∃ F, B ∈ F ∧ ClosedFamily e states cmds F := by
  refine ⟨fun h => ⟨_, h, win_closed e states cmds⟩, ?_⟩
  rintro ⟨F, hb, hf⟩
  apply win_contains (· ∈ F) hf.1 _ B hb
  intro D hd
  obtain ⟨a, ha, hm⟩ := hf.2 D hd
  exact ⟨a, ha, moveOK_iff.mp hm⟩

/-- Any nonempty canonical subset of a winning belief is winning. -/
theorem win_downward {B D : List S} (h : B ∈ win e states cmds)
    (canonical : canon states D = D) (live : D ≠ []) (sub : D ⊆ B) :
    D ∈ win e states cmds := by
  let P := fun D => D ∈ allNonemptyBeliefs states ∧ ∃ B ∈ win e states cmds, D ⊆ B
  apply win_contains P (fun _ h => h.1) _ D ⟨mem_allNonemptyBeliefs.mpr ⟨canonical,live⟩, B,h,sub⟩
  rintro K ⟨_, C, hc, incl⟩
  obtain ⟨a, ha, hm⟩ := win_moves hc
  obtain ⟨ready, post⟩ := moveOK_iff.mp hm
  refine ⟨a, ha, fun s hs => ready s (incl hs), ?_⟩
  intro o hn
  have hs : postList e states K a o ⊆ postList e states C a o := by
    intro t ht
    obtain ⟨ht', s, hm, edge⟩ := mem_postList.mp ht
    exact mem_postList.mpr ⟨ht', s, incl hm, edge⟩
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨mem_allNonemptyBeliefs.mpr ⟨canon_idem .., hn⟩,
    _, post o (List.ne_nil_of_mem (hs ht)), hs⟩

/-- Restrict the command interface and mark precisely the enumerated states
valid. Paired successors of the retained commands are not filtered. -/
def finiteArena (e : Enumeration S A O) (states : List S) (cmds : List A)
    (closed : ClosedStates e states cmds) : Arena :=
  stepArena (fun s a o t => a ∈ cmds ∧ (o,t) ∈ e.successors s a)
    (fun s => s ∈ states) (fun hs edge => closed _ hs _ edge.1 _ edge.2)
    (fun s a => e.permitted s a = true)

def familySets (F : List (List S)) : Set (Set S) :=
  fun K => ∃ B ∈ F, (fun s => s ∈ B) = K

omit [DecidableEq S] [DecidableEq O] in
private theorem ready_finite {closed : ClosedStates e states cmds} {s : S} {a : A} :
    (finiteArena e states cmds closed).Ready s a ↔
      a ∈ cmds ∧ readyTest (e.permitted s a) (e.successors s a) = true := by
  have test := readyTest_iff (Enumeration.arena_corresponds e) s a
  exact ⟨fun ⟨hp, o, t, ha, he⟩ => ⟨ha, test.mpr ⟨hp, o, t, he⟩⟩,
    fun ⟨ha, hr⟩ => by obtain ⟨hp,o,t,he⟩ := test.mp hr; exact ⟨hp,o,t,ha,he⟩⟩

private theorem post_set {closed : ClosedStates e states cmds} {B : List S} {a : A} {o : O}
    (bounded : B ⊆ states) (ha : a ∈ cmds) :
    (fun t => t ∈ postList e states B a o) =
      (fun t => ∃ s ∈ B, (finiteArena e states cmds closed).step s a o t) := by
  funext t
  apply propext
  constructor
  · intro ht
    obtain ⟨_,s,hs,edge⟩ := mem_postList.mp ht
    exact ⟨s,hs,ha,edge⟩
  · rintro ⟨s, hs, _, edge⟩
    exact mem_postList.mpr ⟨closed s (bounded hs) a ha (o,t) edge, s, hs, edge⟩

/-- On the finite presentation, the executable predecessor tests exactly the
pointwise clauses of `ChoiceBoundary.Closed`, with the restricted menu. -/
theorem closedFamily_iff_boundary {F : List (List S)} (closed : ClosedStates e states cmds)
    (base : ∀ B ∈ F, B ∈ allNonemptyBeliefs states) :
    ClosedFamily e states cmds F ↔ ChoiceBoundary.Closed (finiteArena e states cmds closed) (familySets F) := by
  have canonical {B} (h : B ∈ F) := (mem_allNonemptyBeliefs.mp (base B h)).1
  have bounded {B} (h : B ∈ F) : B ⊆ states :=
    fun _ hs => (mem_canon.mp ((canonical h).symm ▸ hs)).1
  constructor
  · rintro hf _ ⟨B, hB, rfl⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (mem_allNonemptyBeliefs.mp (base B hB)).2
    obtain ⟨a, ha, ok⟩ := hf.2 B hB
    obtain ⟨ready, post⟩ := moveOK_iff.mp ok
    refine ⟨⟨s,hs⟩, a, fun s hs => ready_finite.mpr ⟨ha, ready s hs⟩, ?_⟩
    rintro o D ⟨t, ht⟩
    have hp : (fun t => t ∈ postList e states B a o) = D := post_set (bounded hB) ha
    have hmem : t ∈ postList e states B a o := Eq.mpr (congrFun hp t) ht
    exact ⟨_, post o (List.ne_nil_of_mem hmem), hp⟩
  · intro hf
    refine ⟨base, ?_⟩
    intro B hB
    obtain ⟨⟨s, hs⟩, a, ready, post⟩ := hf {s | s ∈ B} ⟨B,hB,rfl⟩
    have ha := (ready_finite.mp (ready s hs)).1
    refine ⟨a, ha, moveOK_iff.mpr ⟨fun t ht => (ready_finite.mp (ready t ht)).2, ?_⟩⟩
    intro o hn
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hn
    have hp := post_set (closed := closed) (o := o) (bounded hB) ha
    have hpost : ∃ s ∈ B, (finiteArena e states cmds closed).step s a o t :=
      Eq.mp (congrFun hp t) ht
    obtain ⟨D, hD, he⟩ := post o ⟨t, hpost⟩
    have same : postList e states B a o = D := by
      have eq : canon states (postList e states B a o) = canon states D :=
        canon_congr fun z _ => Iff.of_eq (congrFun (hp.trans he.symm) z)
      exact (postList_canonical e states B a o).symm.trans (eq.trans (canonical hD))
    exact same.symm ▸ hD

end SourceOracle.Synthesis
