import MemoryMerging

namespace SourceOracle.Synthesis.Examples

abbrev BitState := Option Bool

def bitStates : List BitState := [none, some false, some true]
def bitCmds : List Bool := [false, true]

def bitPlant (report : Bool → Bool) : Enumeration BitState Bool Bool where
  successors
    | none, _ => [(report false, some false), (report true, some true)]
    | some b, _ => [(report b, some b)]
  permitted
    | none, _ => true
    | some b, a => a == b

/-- Independent relational statement of the launch and persistent-world rules. -/
def bitSource (report : Bool → Bool) : Source BitState Bool Bool where
  step s _ o t := ∃ b : Bool, (s = none ∨ s = some b) ∧ t = some b ∧ o = report b
  permitted s a := s = none ∨ s = some a

theorem bit_corresponds (report : Bool → Bool) : Corresponds (bitSource report) (bitPlant report) := by
  constructor
  · intro s a o t
    constructor
    · intro h
      cases s with
      | none =>
        simp only [bitPlant, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        exact h.elim (fun h => ⟨false, Or.inl rfl, h.2, h.1⟩)
          (fun h => ⟨true, Or.inl rfl, h.2, h.1⟩)
      | some b =>
        simp only [bitPlant, List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨b, Or.inr rfl, h.2, h.1⟩
    · rintro ⟨b, start | loop, rfl, rfl⟩
      · rw [start]
        cases b with
        | false => exact List.mem_cons_self
        | true => exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [loop]
        exact List.mem_cons_self
  · intro s a
    cases s with
    | none => simp [bitSource, bitPlant]
    | some b => simpa [bitSource, bitPlant, beq_iff_eq] using (eq_comm : a = b ↔ b = a)

theorem bit_closed (report : Bool → Bool) : ClosedStates (bitPlant report) bitStates bitCmds := by
  intro s _ a _ p hp
  obtain ⟨b, _, ht, _⟩ := ((bit_corresponds report).1 s a p.1 p.2).mp hp
  rw [ht]
  cases b <;> decide

private theorem bit_initial : ([none] : List BitState) ⊆ bitStates := by
  intro s hs
  have eq := List.mem_singleton.mp hs
  subst s
  decide

def summary [DecidableEq S] (e : Enumeration S A O) (initial : List S)
    (result : Option (Result S A O)) : Option (Bool × Nat) :=
  result.map fun r => (certifyInitial e r.ctl r.cert initial r.b0, r.reachable.length)

#eval summary (bitPlant id) [none] (synthesize (bitPlant id) bitStates bitCmds [none])
#eval summary (bitPlant (fun _ => false)) [none]
  (synthesize (bitPlant (fun _ => false)) bitStates bitCmds [none])

theorem bit_launch_positive :
    summary (bitPlant id) [none] (synthesize (bitPlant id) bitStates bitCmds [none]) =
      some (true, 3) := by decide

theorem erased_no_controller {M : Type*} (ctl : Core3.Moore Bool Bool M) (m0 : M) :
    ¬ ∀ n, Safe (bitSource (fun _ => false)) ctl n none m0 := by
  intro hs
  let report : Bool → Bool := fun _ => false
  have menu (m : M) : ctl.move m ∈ bitCmds := by
    cases ctl.move m <;> decide
  obtain ⟨r, hr⟩ := synthesize_complete (bit_corresponds report) (bit_closed report) ctl menu m0
    (initial := [none]) (by decide) bit_initial (fun s hm => by
      have eq := List.mem_singleton.mp hm
      subst s
      exact hs)
  have loss : (synthesize (bitPlant report) bitStates bitCmds [none]).isSome = false := by decide
  rw [hr] at loss
  cases loss

private def codeReport (a o : Bool) : Bool := if a then !o else o

private theorem codeReport_twice (a o : Bool) : codeReport a (codeReport a o) = o := by
  cases a <;> cases o <;> rfl

def bitTarget : Enumeration BitState Bool Bool where
  successors s a := ((bitPlant id).successors s (!a)).map fun (o,t) => (codeReport (!a) o,t)
  permitted s a := (bitPlant id).permitted s (!a)

def bitMap : Core3.GameMap (bitPlant id).arena bitTarget.arena where
  R := {p | p.1 = p.2}
  send := not
  read := codeReport
  valid_dom := fun _ => ⟨trivial,trivial⟩
  ready := by
    intro s t a rel h
    change s = t at rel
    subst t
    obtain ⟨hp,o,t,edge⟩ := h
    refine ⟨?_, codeReport a o, t, ?_⟩
    · change (bitPlant id).permitted s (!(!a)) = true
      change (bitPlant id).permitted s a = true at hp
      simpa only [Bool.not_not] using hp
    · change (codeReport a o,t) ∈ ((bitPlant id).successors s (!(!a))).map
        (fun (r,u) => (codeReport (!(!a)) r,u))
      rw [Bool.not_not]
      exact List.mem_map.mpr ⟨(o,t),edge,rfl⟩
  back := by
    intro s t a o t' rel _ edge
    change s = t at rel
    subst t
    change (o,t') ∈ ((bitPlant id).successors s (!(!a))).map
      (fun (r,u) => (codeReport (!(!a)) r,u)) at edge
    rw [Bool.not_not] at edge
    obtain ⟨⟨r,u⟩, hr, eq⟩ := List.mem_map.mp edge
    change (codeReport a r,u) = (o,t') at eq
    cases eq
    refine ⟨t', ?_, rfl⟩
    change (codeReport a (codeReport a r),t') ∈ (bitPlant id).successors s a
    rw [codeReport_twice]
    exact hr

instance (s : (bitPlant id).arena.State) (t : bitTarget.arena.State) :
    Decidable ((s,t) ∈ bitMap.R) :=
  inferInstanceAs (Decidable ((s : BitState) = (t : BitState)))

def mappedBitSummary : Option (Bool × Nat) := do
  let r ← synthesize (bitPlant id) bitStates bitCmds [none]
  if live : r.b0 ∈ r.reachable then
    let q := r.number live
    let mapped := q.ctl.mapGame bitMap
    let cert := transportCert bitMap bitStates q.cert
    some (certifyInitial bitTarget mapped cert [none] q.m0, r.reachable.length)
  else none

#eval ((win (bitPlant id) bitStates bitCmds).length, mappedBitSummary)

theorem numbered_transport_positive :
    (win (bitPlant id) bitStates bitCmds).length = 5 ∧ mappedBitSummary = some (true,3) := by decide

private theorem one_closed :
    ∀ s ∈ ([1] : List Nat), ∀ a, ∀ p ∈ SourceOracle.Examples.branching.successors s a,
      p.2 ∈ ([1] : List Nat) := by
  intro s hs a p hp
  have eq := List.mem_singleton.mp hs
  subst s
  have ep : p = (true, 1) := List.mem_singleton.mp hp
  exact ep.symm ▸ List.mem_cons_self

private abbrev oneArena := SourceOracle.Examples.branching.closedArena [1] one_closed

private def oneMap : Core3.GameMap SourceOracle.Examples.branching.arena oneArena where
  R := {p | p.1 = p.2 ∧ p.2 ∈ ([1] : List Nat)}
  send := id
  read := fun _ => id
  valid_dom := fun h => ⟨trivial, h.2⟩
  ready := by
    rintro s t a ⟨(eq : s = t), _⟩ h
    exact eq ▸ h
  back := by
    rintro s t a o t' ⟨(eq : s = t), ht⟩ _ edge
    subst t
    exact ⟨t', edge, rfl, one_closed _ ht _ (_,_) edge⟩

private instance (s t : Nat) : Decidable ((s,t) ∈ oneMap.R) :=
  inferInstanceAs (Decidable (s = t ∧ t ∈ ([1] : List Nat)))

/-- Both finite synthesis theorems apply without enumerating the ambient Nat. -/
theorem nat_closed_transport :
    ∃ r : Result Nat Unit Bool,
      synthesize SourceOracle.Examples.branching [1] [()] [1] = some r ∧
      (∃ q : Numbered Nat Unit Bool r.reachable.length,
        ∀ n, Safe SourceOracle.Examples.relational q.ctl n 1 q.m0) ∧
      ∃ live : r.b0 ∈ r.reachable,
        let q := r.number live
        let ctl := q.ctl.mapGame oneMap
        let cert := transportCert oneMap [1] q.cert
        certifyInitial SourceOracle.Examples.branching ctl cert [1] q.m0 = true ∧
          ∀ n, Safe oneArena.asSource ctl n 1 q.m0 := by
  let e := SourceOracle.Examples.branching
  have closed : ClosedStates e [1] [()] := fun s hs a _ => one_closed s hs a
  have covers : ([1] : List Nat) ⊆ [1] := fun _ h => h
  obtain ⟨r, found⟩ : ∃ r, synthesize e [1] [()] [1] = some r := by
    apply synthesize_some_iff.mpr
    decide
  obtain ⟨_, _, q, _, safe⟩ :=
    finite_memory_sufficient SourceOracle.Examples.branching_corresponds closed covers found
  have live := (synthesize_invariant closed covers found).2.2.1
  have transported := synthesize_transport oneMap (e.closedArena_corresponds [1] one_closed)
    closed covers (by decide) found live [1] (fun _ h => h) [1]
    (fun t ht => ⟨t, ht, rfl, ht⟩)
  exact ⟨r, found, ⟨q, safe 1 List.mem_cons_self⟩, live,
    transported.1, transported.2 1 List.mem_cons_self⟩

/-- Reachable-belief numbering is not a minimum-memory algorithm. -/
theorem bit_two_memory : SafeWithMemory (bitSource id) [none] 2 := by
  have h := Antichain.profile_winning (bit_closed id)
  have cover : Antichain.dominatedBy (Antichain.winning (bitPlant id) bitStates bitCmds) [none] =
      true := by decide
  have size : (Antichain.winning (bitPlant id) bitStates bitCmds).length ≤ 2 := by decide
  obtain ⟨q, _, _, safe⟩ := merge_certifies (bit_corresponds id) h (bit_closed id)
    (by decide) cover size
  exact ⟨q.ctl,q.m0,safe⟩

theorem bit_not_one_memory : ¬ SafeWithMemory (bitSource id) [none] 1 := by
  rintro ⟨ctl,m0,safe⟩
  let b := !(ctl.move m0)
  have edge : (bitSource id).step none (ctl.move m0) b (some b) := ⟨b,Or.inl rfl,rfl,rfl⟩
  have allowed := (safe none List.mem_cons_self 1 (some b) (ctl.update m0 b)
    (.next edge (.here 0 (some b) _))).1
  rw [Subsingleton.elim (ctl.update m0 b) m0] at allowed
  cases h : ctl.move m0 <;> simp [bitSource,b,h] at allowed

/- Three persistent worlds, with the identically named command prohibited. -/
def worlds : List BitState := bitStates

def worldPlant : Enumeration BitState BitState Unit where
  successors s _ := [((),s)]
  permitted s a := s != a

def worldSummary (B : List BitState) : Option (Bool × Nat) :=
  summary worldPlant B (synthesize worldPlant worlds worlds B)

#eval ([worldSummary [none, some false], worldSummary [none, some true],
  worldSummary [some false, some true], worldSummary worlds])

theorem world_pairs_not_triple :
    worldSummary [none, some false] = some (true, 1) ∧
    worldSummary [none, some true] = some (true, 1) ∧
    worldSummary [some false, some true] = some (true, 1) ∧
    worldSummary worlds = none := by decide

def cell (view : BitState → C) [DecidableEq C] (w : BitState) : List BitState :=
  worlds.filter fun t => decide (view t = view w)

/-- A release needs a safe controller on every whole cell, not just pairs. -/
def SafePartition [DecidableEq C] (view : BitState → C) : Prop :=
  ∀ w, (worldSummary (cell view w)).isSome = true

private theorem world_mem (w : BitState) : w ∈ worlds := by
  cases w with
  | none => decide
  | some b => cases b <;> decide

private theorem world_closed : ClosedStates worldPlant worlds worlds := by
  intro s _ a _ p hp
  have eq : p = ((),s) := List.mem_singleton.mp hp
  exact eq.symm ▸ world_mem s

theorem safePartition_sound [DecidableEq C] {view : BitState → C} (h : SafePartition view) :
    ∀ w, ∃ (ctl : Core3.Moore BitState Unit (List BitState)) (m0 : List BitState),
      ∀ s ∈ cell view w, ∀ n, Safe worldPlant.arena.asSource ctl n s m0 := by
  intro w
  have hs := h w
  cases found : synthesize worldPlant worlds worlds (cell view w) with
  | none => simp [worldSummary, summary, found] at hs
  | some r => exact ⟨r.ctl, r.b0, synthesize_safe worldPlant.arena_corresponds
      world_closed (fun _ ht => List.mem_of_mem_filter ht) found⟩

theorem safePartition_complete [DecidableEq C] {view : BitState → C} {M : Type*}
    (h : ∀ w, ∃ (ctl : Core3.Moore BitState Unit M) (m0 : M),
      ∀ s ∈ cell view w, ∀ n, Safe worldPlant.arena.asSource ctl n s m0) :
    SafePartition view := by
  intro w
  obtain ⟨ctl,m0,hs⟩ := h w
  have hw : w ∈ cell view w := List.mem_filter.mpr ⟨world_mem w, by simp⟩
  obtain ⟨r, found⟩ := synthesize_complete worldPlant.arena_corresponds world_closed
    ctl (fun m => world_mem (ctl.move m)) m0 (List.ne_nil_of_mem hw)
    (fun _ ht => List.mem_of_mem_filter ht) hs
  simp [worldSummary, summary, found]

def mergeFalse : BitState → Bool
  | some true => true
  | _ => false

def mergeTrue : BitState → Bool
  | some false => true
  | _ => false

theorem mergeFalse_safe : SafePartition mergeFalse := by
  intro w; cases w with
  | none => decide
  | some b => cases b <;> decide

theorem mergeTrue_safe : SafePartition mergeTrue := by
  intro w; cases w with
  | none => decide
  | some b => cases b <;> decide

theorem no_coarsest_safe_partition [DecidableEq C] (view : BitState → C)
    (safe : SafePartition view)
    (coarsens : ∀ candidate : BitState → Bool, SafePartition candidate →
      ∀ s t, candidate s = candidate t → view s = view t) : False := by
  have l := coarsens mergeFalse mergeFalse_safe (some false) none rfl
  have r := coarsens mergeTrue mergeTrue_safe (some true) none rfl
  have all : cell view none = worlds := by
    unfold cell worlds bitStates
    simp [l, r]
  have impossible := safe none
  rw [all, world_pairs_not_triple.2.2.2] at impossible
  cases impossible

/- Dropping the false branch leaves a self-consistent certificate for a false table. -/
def badEnum : Enumeration Nat Unit Bool where
  successors s _ := [(true, if s == 0 then 1 else s)]
  permitted s _ := s != 2

def omittedStates : List Nat := [0,1,2]

#eval (summary SourceOracle.Examples.branching [0]
    (synthesize SourceOracle.Examples.branching omittedStates [()] [0]),
  summary badEnum [0] (synthesize badEnum omittedStates [()] [0]))

theorem omitted_false_accept :
    summary SourceOracle.Examples.branching [0]
        (synthesize SourceOracle.Examples.branching omittedStates [()] [0]) = none ∧
      summary badEnum [0] (synthesize badEnum omittedStates [()] [0]) = some (true, 2) := by decide

theorem omitted_not_corresponds : ¬ Corresponds SourceOracle.Examples.relational badEnum := by
  intro h
  have branch : SourceOracle.Examples.relational.step 0 () false 2 := by decide
  exact (by decide : (false,2) ∉ badEnum.successors 0 ()) ((h.1 0 () false 2).mpr branch)

end SourceOracle.Synthesis.Examples
