import Pigeonhole
import ProgressSynthesize

namespace SourceOracle.Contracts.ExactDedupB3
open Core3 (Moore)
open Synthesis Synthesis.Terminal

abbrev Subset (m : Nat) := Fin m → Bool
abbrev Phase (m : Nat) := Nat ⊕ Fin m
abbrev State (m : Nat) := Subset m × Phase m
abbrev Obs (m : Nat) := Bool ⊕ Fin m

local instance (m : Nat) : DecidableEq (Subset m) := FlagVector.decEq m

/-- Before the query, there is one record opportunity per identity, in
fixed decreasing order. The chosen subset determines the Boolean records.
At the common cut any one identity may be queried; there is no further read. -/
inductive Step : State m → Unit → Obs m → State m → Prop where
  | record (h : n < m) : Step (f,.inl (n+1)) () (.inl (f ⟨n,h⟩)) (f,.inl n)
  | query : Step (f,.inl 0) () (.inr i) (f,.inr i)

private def permitted : State m → Prop
  | (_, .inl 0) => 0 < m
  | (_, .inl (n+1)) => n < m
  | (_, .inr _) => False

private def truth : State m → Bool → Prop
  | (f,.inr i), d => d = f i
  | (_, .inl 0), d => m = 0 ∧ d = false
  | (_, .inl (_+1)), _ => False

def source (m : Nat) : TermSource (State m) Unit (Obs m) Bool :=
  ⟨⟨Step, fun s _ => permitted s⟩, truth⟩

def table (m : Nat) : TermEnum (State m) Unit (Obs m) Bool where
  successors
    | (f,.inl 0), _ => (List.finRange m).map fun i => (.inr i,(f,.inr i))
    | (f,.inl (n+1)), _ => if h : n < m then [(.inl (f ⟨n,h⟩),(f,.inl n))] else []
    | (_, .inr _), _ => []
  permitted s _ := match s.2 with
    | .inl 0 => decide (0 < m)
    | .inl (n+1) => decide (n < m)
    | .inr _ => false
  terminal
    | (f,.inr i), d => decide (d = f i)
    | (_, .inl 0), d => decide (m = 0) && !d
    | (_, .inl (_+1)), _ => false

theorem corresponds (m : Nat) : TermCorresponds (source m) (table m) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨f,n | i⟩ ⟨⟩ o t
    · cases n with
      | zero =>
        constructor
        · intro h
          obtain ⟨i,_,eq⟩ := List.mem_map.mp h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .query
        · intro h
          cases h
          exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
      | succ n =>
        constructor
        · intro h
          change (o,t) ∈ (if hn : n < m then [_] else []) at h
          split at h
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
            exact .record (by assumption)
          · cases h
        · intro h
          cases h with
          | record hn => simp [table, hn]
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · rintro ⟨f,n | i⟩ ⟨⟩
    · cases n <;> simp [source, table, permitted]
    · simp [source, table, permitted]
  · rintro ⟨f,n | i⟩ d
    · cases n <;> simp [source, table, truth]
    · exact decide_eq_true_iff

def states (m : Nat) : List (State m) := (FlagVector.all m).flatMap fun f =>
  (List.finRange (m+1)).map (fun i => (f,.inl i.val)) ++
    (List.finRange m).map (fun i => (f,.inr i))

theorem closed (m : Nat) : ClosedStates (table m).toEnumeration (states m) [()] := by
  rintro s _ ⟨⟩ _ ⟨o,t⟩ row
  have edge := (corresponds m).1.1 .. |>.mp row
  cases edge with
  | record hn =>
    exact List.mem_flatMap.mpr ⟨_,FlagVector.complete _,List.mem_append_left _
      (List.mem_map.mpr ⟨⟨_,hn.trans (Nat.lt_succ_self _)⟩,List.mem_finRange _,rfl⟩)⟩
  | query =>
    exact List.mem_flatMap.mpr ⟨_,FlagVector.complete _,List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)⟩

def initial (m : Nat) : List (State m) := (FlagVector.all m).map fun f => (f,.inl m)

def records (f : Subset m) : List (Fin m) := (List.finRange m).filter f

theorem exact_report (f : Subset m) (i : Fin m) :
    (source m).terminal (f,.inr i) true ↔ i ∈ records f := by
  change true = f i ↔ i ∈ records f
  rw [records, List.mem_filter]
  exact ⟨fun eq => ⟨List.mem_finRange i,eq.symm⟩,fun h => h.2.symm⟩

private def scan (ctl : Moore (Action Unit Bool) (Obs m) M) (f : Subset m) :
    (n : Nat) → n ≤ m → M → M
  | 0, _, q => q
  | n+1, le, q =>
    let hn := Nat.lt_of_succ_le le
    scan ctl f n hn.le (ctl.update q (.inl (f ⟨n,hn⟩)))

private theorem cut_safe {ctl : Moore (Action Unit Bool) (Obs m) M} (f : Subset m)
    (n : Nat) (le : n ≤ m) (q : M)
    (safe : ∀ j, TerminalSafe (source m) ctl j (f,.inl n) q) :
    ∀ j, TerminalSafe (source m) ctl j (f,.inl 0) (scan ctl f n le q) := by
  induction n generalizing q with
  | zero => exact safe
  | succ n ih =>
    have move : ctl.move q = .cont () := by
      have atStart := safe 0 _ _ (.here 0 _ _)
      cases hm : ctl.move q with
      | stop d => rw [hm] at atStart; exact False.elim atStart
      | cont a => cases a; rfl
    exact ih (Nat.lt_of_succ_le le).le _ (fun j t p path =>
      safe (j+1) t p (.next move (.record (Nat.lt_of_succ_le le)) path))

private theorem query_exact {ctl : Moore (Action Unit Bool) (Obs m) M} {q : M}
    (f : Subset m) (i : Fin m) (safe : ∀ j, TerminalSafe (source m) ctl j (f,.inl 0) q) :
    ctl.move (ctl.update q (.inr i)) = .stop (f i) := by
  have move : ctl.move q = .cont () := by
    have root := safe 0 _ _ (.here 0 _ _)
    cases hm : ctl.move q with
    | stop d =>
      rw [hm] at root
      have zero : m = 0 := root.1
      exact False.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) zero)
    | cont a => cases a; rfl
  have after := safe 1 _ _ (.next move (.query (i := i)) (.here 0 _ _))
  cases hm : ctl.move (ctl.update q (.inr i)) with
  | cont a => rw [hm] at after; exact False.elim after.1
  | stop d =>
    rw [hm] at after
    exact congrArg Action.stop (show d = f i from after)

/-- In-framework converse: at the cut, fewer than `2^m` finite modes
cannot support even safety (hence cannot guarantee a truthful stop). -/
theorem no_terminalSafe {k m : Nat} (small : k < 2^m)
    (ctl : Moore (Action Unit Bool) (Obs m) (Fin k)) (q : Fin k) :
    ¬ ∀ s ∈ initial m, ∀ j, TerminalSafe (source m) ctl j s q := by
  intro safe
  let mode (f : Subset m) := scan ctl f m (Nat.le_refl _) q
  obtain ⟨u,v,_,merged,i,disagree⟩ := subset_collision mode small
  have answer (f : Subset m) : ctl.move (ctl.update (mode f) (.inr i)) = .stop (f i) :=
    query_exact f i (cut_safe f m (Nat.le_refl _) q (safe _
      (List.mem_map.mpr ⟨f,FlagVector.complete f,rfl⟩)))
  have a := answer u
  rw [merged] at a
  exact disagree (Action.stop.inj (a.symm.trans (answer v)))

theorem no_reachesStop {k m : Nat} (small : k < 2^m) :
    ¬ ∃ (ctl : Moore (Action Unit Bool) (Obs m) (Fin k)) (q : Fin k),
      ∀ s ∈ initial m, ∃ n, ReachesStop (source m) ctl n s q := by
  rintro ⟨ctl,q,good⟩
  exact no_terminalSafe small ctl q (fun s hs j => by
    obtain ⟨_,run⟩ := good s hs
    exact reachesStop_terminalSafe run j)

theorem no_uniform_memory (k : Nat) :
    ¬ ∀ m, ∃ (ctl : Moore (Action Unit Bool) (Obs m) (Fin k)) (q : Fin k),
      ∀ s ∈ initial m, ∃ n, ReachesStop (source m) ctl n s q :=
  fun h => no_reachesStop (m := k) (Nat.lt_pow_self (by decide : 1 < 2)) (h k)

/-- A record pushes its bit into cell zero. With the stipulated descending
scan order, the full register then already indexes bits by identity. The
query observation is separately tagged, so no scan counter is needed. -/
def push (bit : Bool) : {m : Nat} → Subset m → Subset m
  | 0, _ => Fin.elim0
  | _+1, f => Fin.cases bit (fun i => f i.castSucc)

abbrev Mode (m : Nat) := Subset m ⊕ Bool

def vectorController (m : Nat) : Moore (Action Unit Bool) (Obs m) (Mode m) where
  move
    | .inl _ => if m = 0 then .stop false else .cont ()
    | .inr b => .stop b
  update q o := match q,o with
    | .inl f, .inl b => .inl (push b f)
    | .inl f, .inr i => .inr (f i)
    | .inr b, _ => .inr b

private def Loaded (f q : Subset m) (remaining : Nat) : Prop :=
  ∀ j : Fin m, ∀ lt : j.val+remaining < m, q j = f ⟨j.val+remaining,lt⟩

private theorem load_record {f q : Subset m} (h : n < m) (loaded : Loaded f q (n+1)) :
    Loaded f (push (f ⟨n,h⟩) q) n := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro lt
      change f ⟨n,h⟩ = f ⟨(0 : Fin (m+1)).val+n,lt⟩
      exact congrArg f (Fin.ext (Nat.zero_add n).symm)
    · intro lt
      have eq : j.castSucc.val + (n+1) = j.succ.val + n := by
        change j.val+(n+1) = (j.val+1)+n
        rw [Nat.add_succ, Nat.add_right_comm j.val 1 n]
      have bit := loaded j.castSucc (eq.symm ▸ lt)
      exact bit.trans (congrArg f (Fin.ext eq))

private theorem load_reaches (f q : Subset m) (n : Nat) (le : n ≤ m) (loaded : Loaded f q n) :
    ReachesStop (source m) (vectorController m) (n+1) (f,.inl n) (.inl q) := by
  induction n generalizing q with
  | zero =>
    by_cases empty : m = 0
    · exact .stop (ite_eq_left empty) ⟨empty,rfl⟩
    · have positive := Nat.pos_of_ne_zero empty
      let i : Fin m := ⟨0,positive⟩
      refine .cont (ite_eq_right empty) ⟨positive,.inr i,_,Step.query⟩ ?_
      intro o t edge
      change Step _ _ o t at edge
      cases edge
      exact .stop rfl (loaded _ (by simp))
  | succ n ih =>
    have lt := Nat.lt_of_succ_le le
    refine .cont (ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt lt)))
      ⟨lt,_,_,Step.record lt⟩ ?_
    intro o t edge
    change Step _ _ o t at edge
    cases edge with
    | record h => exact ih _ lt.le (load_record h loaded)

def initialVector (m : Nat) : Mode m := .inl (fun _ => false)

theorem vector_reachesStop (m : Nat) (s : State m) (start : s ∈ initial m) :
    ReachesStop (source m) (vectorController m) (m+1) s (initialVector m) := by
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp start
  exact load_reaches f _ m (Nat.le_refl _) fun j lt =>
    False.elim (Nat.not_lt_of_ge (Nat.le_add_left m j.val) lt)

theorem vector_terminalSafe (m : Nat) (s : State m) (start : s ∈ initial m) (n : Nat) :
    TerminalSafe (source m) (vectorController m) n s (initialVector m) :=
  reachesStop_terminalSafe (vector_reachesStop m s start) n

def modes (m : Nat) : List (Mode m) :=
  .inr false :: .inr true :: (FlagVector.all m).map Sum.inl

theorem mode_count (m : Nat) : (modes m).length = 2^m+2 := by
  simp [modes,FlagVector.length_all,Nat.add_assoc]

private theorem mem_modes (q : Mode m) : q ∈ modes m := by
  cases q with
  | inl f =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,FlagVector.complete f,rfl⟩))
  | inr b =>
    cases b
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

local instance : DecidableEq (Mode m) := inferInstanceAs (DecidableEq (Subset m ⊕ Bool))

private def locate [DecidableEq X] (xs : List X) (x : X) (h : x ∈ xs) : Fin xs.length :=
  match xs with
  | [] => False.elim (List.not_mem_nil h)
  | y :: ys =>
    if eq : x = y then ⟨0,Nat.zero_lt_succ _⟩
    else (locate ys x ((List.mem_cons.mp h).resolve_left eq)).succ

private theorem get_locate [DecidableEq X] (xs : List X) (x : X) (h : x ∈ xs) :
    xs[(locate xs x h).val] = x := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [locate,eq]
    · simp [locate,eq,ih]

private def number (q : Mode m) : Fin (2^m+2) :=
  (locate (modes m) q (mem_modes q)).cast (mode_count m)

private def decode (q : Fin (2^m+2)) : Mode m :=
  (modes m)[q.val]'(q.isLt.trans_le (mode_count m).ge)

private theorem decode_number (q : Mode m) : decode (number q) = q :=
  get_locate _ _ _

def numberedController (m : Nat) : Moore (Action Unit Bool) (Obs m) (Fin (2^m+2)) where
  move q := (vectorController m).move (decode q)
  update q o := number ((vectorController m).update (decode q) o)

theorem numbered_reachesStop (m : Nat) (s : State m) (start : s ∈ initial m) :
    ReachesStop (source m) (numberedController m) (m+1) s (number (initialVector m)) := by
  have transport {n t q} (run : ReachesStop (source m) (vectorController m) n t q) :
      ReachesStop (source m) (numberedController m) n t (number q) := by
    induction run with
    | stop move truth => exact .stop (by simpa [numberedController,decode_number] using move) truth
    | cont move ready _ ih =>
      refine .cont (by simpa [numberedController,decode_number] using move) ready ?_
      intro o u edge
      simpa [numberedController,decode_number] using ih o u edge
  exact transport (vector_reachesStop m s start)

private theorem fin_list_capacity (xs : List (Fin k)) (distinct : xs.Nodup) : xs.length ≤ k := by
  apply Nat.le_of_not_gt
  intro large
  let value (i : Fin (k+1)) : Fin k := xs[i.val]'(i.isLt.trans_le (Nat.succ_le_of_lt large))
  obtain ⟨i,j,neq,eq⟩ := pigeonhole value
  exact neq (Fin.ext (distinct.getElem_inj.mp eq))

/-- The cut alone needs `2^m` continuing modes. A positive alphabet also
needs two distinct Moore stop modes, disjoint from that entire cut. -/
theorem exact_positive_lower {m k : Nat} (positive : 0 < m)
    (ctl : Moore (Action Unit Bool) (Obs m) (Fin k)) (q : Fin k)
    (safe : ∀ s ∈ initial m, ∀ n, TerminalSafe (source m) ctl n s q) : 2^m+2 ≤ k := by
  let mode (f : Subset m) := scan ctl f m (Nat.le_refl _) q
  let i : Fin m := ⟨0,positive⟩
  have atCut (f : Subset m) : ∀ n, TerminalSafe (source m) ctl n (f,.inl 0) (mode f) :=
    cut_safe f m (Nat.le_refl _) q (safe _ (List.mem_map.mpr ⟨f,FlagVector.complete f,rfl⟩))
  have cont (f : Subset m) : ctl.move (mode f) = .cont () := by
    have root := atCut f 0 _ _ (.here 0 _ _)
    cases hm : ctl.move (mode f) with
    | stop d =>
      rw [hm] at root
      exact False.elim (Nat.ne_of_gt positive root.1)
    | cont a => cases a; rfl
  have inj (u v : Subset m) (eq : mode u = mode v) : u = v := by
    funext j
    have answer := query_exact u j (atCut u)
    rw [eq] at answer
    exact Action.stop.inj (answer.symm.trans (query_exact v j (atCut v)))
  let stopMode (b : Bool) := ctl.update (mode (fun _ => b)) (.inr i)
  have stop (b : Bool) : ctl.move (stopMode b) = .stop b := query_exact _ i (atCut _)
  have outside (b : Bool) : stopMode b ∉ (FlagVector.all m).map mode := by
    intro h
    obtain ⟨f,_,eq⟩ := List.mem_map.mp h
    have impossible := (cont f).symm.trans ((congrArg ctl.move eq).trans (stop b))
    cases impossible
  have distinct : ([stopMode false,stopMode true] ++ (FlagVector.all m).map mode).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨outside true,?_⟩⟩
    · intro h
      rcases List.mem_cons.mp h with eq | h
      · exact Bool.noConfusion (Action.stop.inj ((stop false).symm.trans
          ((congrArg ctl.move eq).trans (stop true))))
      · exact outside false h
    · exact List.pairwise_map.mpr ((FlagVector.nodup_all m).imp fun ne eq => ne (inj _ _ eq))
  simpa [FlagVector.length_all,Nat.add_assoc] using fin_list_capacity _ distinct

def emptyController : Moore (Action Unit Bool) (Obs 0) (Fin 1) :=
  ⟨fun _ => .stop false,fun q _ => q⟩

theorem empty_reachesStop (s : State 0) (start : s ∈ initial 0) :
    ReachesStop (source 0) emptyController 0 s 0 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp start
  exact .stop rfl ⟨rfl,rfl⟩

def minimumModes : Nat → Nat
  | 0 => 1
  | m+1 => 2^(m+1)+2

theorem tight (m : Nat) :
    (∃ (ctl : Moore (Action Unit Bool) (Obs m) (Fin (minimumModes m))) (q : Fin (minimumModes m)),
      ∀ s ∈ initial m, ReachesStop (source m) ctl (m+1) s q) ∧
    (∀ k (ctl : Moore (Action Unit Bool) (Obs m) (Fin k)) (q : Fin k),
      (∀ s ∈ initial m, ∀ n, TerminalSafe (source m) ctl n s q) → minimumModes m ≤ k) := by
  cases m with
  | zero =>
    exact ⟨⟨emptyController,(0 : Fin 1),fun s hs => (empty_reachesStop s hs).weaken (Nat.zero_le _)⟩,
      fun _ _ q _ => Nat.succ_le_of_lt (Nat.zero_le q.val |>.trans_lt q.isLt)⟩
  | succ m =>
    exact ⟨⟨numberedController (m+1),number (initialVector (m+1)),numbered_reachesStop (m+1)⟩,
      fun _ ctl q safe => exact_positive_lower (Nat.zero_lt_succ m) ctl q safe⟩

private def exampleSolution := AntichainProgress.solve (table 1) (states 1) [()] [false,true] (initial 1)

private def summary := exampleSolution.map fun r =>
  (certifyRankInitial (table 1) r.ctl r.cert r.rank (initial 1) r.b0, r.rank r.b0)

set_option maxRecDepth 10000 in
theorem one_identity_accepted : summary = some (true,2) := by decide +kernel

#eval summary

end SourceOracle.Contracts.ExactDedupB3
