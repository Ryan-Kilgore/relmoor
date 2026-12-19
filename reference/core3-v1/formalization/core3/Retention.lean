import Mathlib.Data.List.Induction
import ProgressSynthesize
import Simulation

namespace SourceOracle.Contracts.Retention
open Synthesis Synthesis.Terminal

/-- The only store data are at most `c` identities; the second field is a proof. -/
abbrev Store (ID : Type) (c : Nat) := { recent : List ID // recent.length ≤ c }

def empty : Store ID c := ⟨[], Nat.zero_le _⟩

/-- Feed a receipt for an independently established first processing.
An ordinary probe or submit is not such a receipt. -/
def remember (s : Store ID c) (i : ID) : Store ID c :=
  ⟨(i :: s.val).take c, List.length_take_le ..⟩

def runStore (c : Nat) (receipts : List ID) : Store ID c :=
  receipts.foldl remember empty

private theorem runStore_recent (c : Nat) (xs : List ID) :
    (runStore c xs).val = xs.reverse.take c := by
  induction xs using List.reverseRecOn with
  | nil => simp [runStore, empty]
  | append_singleton xs i ih =>
    rw [runStore, List.foldl_append]
    change ((i :: (runStore c xs).val).take c) = (xs ++ [i]).reverse.take c
    rw [ih, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases c with
    | zero => rfl
    | succ c => simp [List.take_take]

theorem prepend_forgotten (i : ID) (xs : List ID) (full : c ≤ xs.length) :
    runStore c (i :: xs) = runStore c xs := by
  apply Subtype.ext
  rw [runStore_recent, runStore_recent, List.reverse_cons]
  exact List.take_append_of_le_length (by simpa using full)

theorem forgotten_collision (c : Nat) :
    runStore c (List.range (c + 1)) = runStore c ((List.range c).map (· + 1)) := by
  rw [List.range_succ_eq_map]
  exact prepend_forgotten 0 _ (by simp)

theorem execute_on_unseen_duplicates (c : Nat) (execute : Store Nat c → Nat → Bool)
    (allows : execute (runStore c ((List.range c).map (· + 1))) 0 = true) :
    0 ∈ List.range (c + 1) ∧ execute (runStore c (List.range (c + 1))) 0 = true :=
  ⟨List.mem_range.mpr (Nat.zero_lt_succ _), (forgotten_collision c).symm ▸ allows⟩

/-- An unqualified `unseen` answer on the never-seen history is also
given on the previously processed (but evicted) history. -/
theorem no_exact_unseen (c : Nat) (classify : Store Nat c → Nat → Bool) :
    ¬ ∀ xs : List Nat, classify (runStore c xs) 0 = true ↔ 0 ∉ xs := by
  intro exactness
  have miss : 0 ∉ (List.range c).map (· + 1) := by simp
  obtain ⟨hit, wrong⟩ := execute_on_unseen_duplicates c classify ((exactness _).mpr miss)
  exact (exactness _).mp wrong hit

inductive Command (m : Nat) where
  | submit (i : Fin m)
  | probe (i : Fin m)
  deriving DecidableEq, Repr

private def identity : Command m → Fin m
  | .submit i | .probe i => i

inductive Status where
  | retained | unknown
  deriving DecidableEq, Repr

abbrev Diagnosis (m : Nat) := Fin m × Status

def status (s : Store (Fin m) c) (i : Fin m) : Status :=
  if s.val.any (fun j => decide (j.val = i.val)) then .retained else .unknown

def Classifies (s : Store (Fin m) c) (i : Fin m) : Status → Prop
  | .retained => i ∈ s.val
  | .unknown => i ∉ s.val

theorem classifies_iff (s : Store (Fin m) c) (i : Fin m) (d : Status) :
    status s i = d ↔ Classifies s i d := by
  have hit : s.val.any (fun j => decide (j.val = i.val)) = true ↔ i ∈ s.val := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨j,h,e⟩ => (Fin.ext (of_decide_eq_true e) : j = i) ▸ h,
      fun h => ⟨i,h,decide_eq_true rfl⟩⟩
  by_cases h : s.val.any (fun j => decide (j.val = i.val)) = true
  · have present := hit.mp h
    cases d with
    | retained => exact ⟨fun _ => present, fun _ => ite_eq_left h⟩
    | unknown => exact ⟨fun eq => Status.noConfusion ((ite_eq_left h).symm.trans eq),
        fun miss => (miss present).elim⟩
  · have absent : i ∉ s.val := fun p => h (hit.mpr p)
    cases d with
    | retained => exact ⟨fun eq => Status.noConfusion ((ite_eq_right h).symm.trans eq),
        fun present => (absent present).elim⟩
    | unknown => exact ⟨fun _ => absent, fun _ => ite_eq_right h⟩

def source (m c : Nat) : TermSource (Store (Fin m) c) (Command m) Status (Diagnosis m) :=
  ⟨⟨fun s a o t => t = s ∧ Classifies s (identity a) o, fun _ _ => True⟩,
    fun s (i,d) => Classifies s i d⟩

def table (m c : Nat) : TermEnum (Store (Fin m) c) (Command m) Status (Diagnosis m) :=
  ⟨⟨fun s a => [(status s (identity a),s)], fun _ _ => true⟩,
    fun s (i,d) => decide (status s i = d)⟩

theorem corresponds (m c : Nat) : TermCorresponds (source m c) (table m c) := by
  refine ⟨⟨?_,fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩,?_⟩
  · intro s a o t
    change (o,t) ∈ [_] ↔ t = s ∧ Classifies s (identity a) o
    simp [← classifies_iff, eq_comm, and_comm]
  · rintro s ⟨i,d⟩
    exact decide_eq_true_iff.trans (classifies_iff s i d)

theorem zero_capacity_unknown (s : Store (Fin m) 0) (i : Fin m) : status s i = .unknown := by
  apply (classifies_iff s i .unknown).mpr
  have emptyList : s.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero s.property)
  rw [Classifies, emptyList]
  exact List.not_mem_nil

theorem submit_stutters {s t : Store (Fin m) c} {i : Fin m} {o : Status}
    (edge : (source m c).step s (.submit i) o t) : t = s := edge.1

/-- Specification only: `ever` is not read by the store, its table, or a controller.
The invariant says that a retained receipt witnesses processing, not submission. -/
structure Truth (ID : Type) (c : Nat) where
  ever : ID → Bool
  store : Store ID c
  sound : ∀ i ∈ store.val, ever i = true

def initialTruth : Truth ID c :=
  ⟨fun _ => false, empty, fun _ h => False.elim (List.not_mem_nil h)⟩

def record [DecidableEq ID] (s : Truth ID c) (i : ID) : Truth ID c where
  ever j := if j = i then true else s.ever j
  store := remember s.store i
  sound j hj := by
    rcases List.mem_cons.mp (List.mem_of_mem_take hj) with rfl | old
    · simp
    · simp [s.sound j old]

inductive Event (m : Nat) where
  | request (a : Command m) (o : Status)
  | processed (i : Fin m)

/-- Only independent fresh processing can add a receipt. An ordinary request
stutters even on a miss; no authority to execute is inferred from absence. -/
inductive HistoryStep : Truth (Fin m) c → Event m → Truth (Fin m) c → Prop where
  | request : (source m c).step s.store a o s.store → HistoryStep s (.request a o) s
  | receipt : s.ever i = false → HistoryStep s (.processed i) (record s i)

private theorem ever_preserved {i : Fin m} (path : Core3.StepTrace
    (fun s e (_ : Unit) t => HistoryStep (c := c) s e t) s word t)
    (h : s.ever i = true) : t.ever i = true := by
  induction path with
  | nil => exact h
  | cons edge _ ih =>
    apply ih
    cases edge with
    | request => exact h
    | receipt => simp [record, h]

theorem no_second_processing {i : Fin m} (first : HistoryStep (c := c) s (.processed i) t)
    (later : Core3.StepTrace (fun s e (_ : Unit) t => HistoryStep (c := c) s e t) t word u) :
    ∀ v, ¬ HistoryStep u (.processed i) v := by
  have hit : t.ever i = true := by cases first; simp [record]
  have kept := ever_preserved later hit
  intro _ second
  cases second with
  | receipt miss => rw [kept] at miss; cases miss

theorem retained_was_processed (s : Truth (Fin m) c) (h : status s.store i = .retained) :
    s.ever i = true := s.sound _ ((classifies_iff ..).mp h)

private def words (alphabet : List X) : Nat → List (List X)
  | 0 => [[]]
  | c+1 => [] :: alphabet.flatMap fun x => (words alphabet c).map (List.cons x)

private theorem mem_words {alphabet : List X} (complete : ∀ x, x ∈ alphabet) (xs : List X) :
    xs ∈ words alphabet c ↔ xs.length ≤ c := by
  induction c generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ c ih =>
    cases xs with
    | nil => exact ⟨fun _ => Nat.zero_le _,fun _ => List.mem_cons_self⟩
    | cons x xs =>
      constructor
      · intro hx
        obtain ⟨y,_,h⟩ := List.mem_flatMap.mp (List.mem_cons.mp hx |>.resolve_left (by simp))
        obtain ⟨ys,hy,eq⟩ := List.mem_map.mp h
        obtain ⟨_,rfl⟩ := List.cons.inj eq
        exact Nat.succ_le_succ ((ih ys).mp hy)
      · intro len
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,complete x,
          List.mem_map.mpr ⟨xs,(ih xs).mpr (Nat.le_of_succ_le_succ len),rfl⟩⟩)

def states (m c : Nat) : List (Store (Fin m) c) :=
  (words (List.finRange m) c).attach.map fun xs =>
    ⟨xs.val, (mem_words List.mem_finRange _).mp xs.property⟩

theorem mem_states (s : Store (Fin m) c) : s ∈ states m c :=
  List.mem_map.mpr ⟨⟨s.val, (mem_words List.mem_finRange _).mpr s.property⟩, List.mem_attach ..,
    Subtype.ext rfl⟩

theorem closed (m c : Nat) (menu : List (Command m)) :
    ClosedStates (table m c).toEnumeration (states m c) menu :=
  fun _ _ _ _ p _ => mem_states p.2

private def id0 : Fin 2 := 0
private def cut : List (Store (Fin 2) 1) := [empty,remember empty id0]

private def solveRequest (a : Command 2) := AntichainProgress.solve (table 2 1) (states 2 1)
  [a] [(identity a,.retained),(identity a,.unknown)] cut

private def summary (a : Command 2) := (solveRequest a).map fun r =>
  (certifyRankInitial (table 2 1) r.ctl r.cert r.rank cut r.b0,r.rank r.b0,
    [r.ctl.move r.b0,r.ctl.move (r.ctl.update r.b0 .unknown),
      r.ctl.move (r.ctl.update r.b0 .retained)])

set_option maxRecDepth 10000 in
theorem probe_accepted : summary (.probe id0) = some (true,1,
    [.cont (.probe id0),.stop (id0,.unknown),.stop (id0,.retained)]) := by decide +kernel

set_option maxRecDepth 10000 in
theorem submit_accepted : summary (.submit id0) = some (true,1,
    [.cont (.submit id0),.stop (id0,.unknown),.stop (id0,.retained)]) := by decide +kernel

#eval ((states 2 1).length, summary (.probe id0), summary (.submit id0))

namespace Processing

abbrev Policy (ID : Type) (c : Nat) := Store ID c → ID → Bool

inductive Obs where
  | retained | unknown | processed
  deriving DecidableEq, Repr

private def row (allow : Policy (Fin m) c) (s : Store (Fin m) c)
    (a : Command m) : Obs × Store (Fin m) c :=
  match status s (identity a) with
  | .retained => (.retained,s)
  | .unknown => match a with
    | .probe _ => (.unknown,s)
    | .submit i => if allow s i then (.processed,remember s i) else (.unknown,s)

/-- Policy-directed execution is an actual source edge and does not consult
the lifetime truth bit. A retained hit never executes or refreshes. -/
def source (allow : Policy (Fin m) c) :
    TermSource (Store (Fin m) c) (Command m) Obs (Diagnosis m) :=
  ⟨⟨Core3.graph (row allow),fun _ _ => True⟩,fun s (i,d) => Classifies s i d⟩

def table (allow : Policy (Fin m) c) :
    TermEnum (Store (Fin m) c) (Command m) Obs (Diagnosis m) :=
  ⟨⟨fun s a => [row allow s a],fun _ _ => true⟩,fun s (i,d) => decide (status s i = d)⟩

theorem corresponds (allow : Policy (Fin m) c) : TermCorresponds (source allow) (table allow) :=
  ⟨⟨fun _ _ _ _ => List.mem_singleton.trans eq_comm, fun _ _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩,
    fun s (i,d) => decide_eq_true_iff.trans (classifies_iff s i d)⟩

theorem closed (allow : Policy (Fin m) c) (menu : List (Command m)) :
    ClosedStates (table allow).toEnumeration (states m c) menu :=
  fun _ _ _ _ p _ => mem_states p.2

private def truthRow (allow : Policy (Fin m) c) (s : Truth (Fin m) c)
    (a : Command m) : Obs × Truth (Fin m) c :=
  let reply := (row allow s.store a).1
  (reply, if reply = .processed then record s (identity a) else s)

def truthSource (allow : Policy (Fin m) c) :
    TermSource (Truth (Fin m) c) (Command m) Obs (Diagnosis m) :=
  ⟨⟨Core3.graph (truthRow allow),fun _ _ => True⟩,(source allow).terminal ∘ Truth.store⟩

/-- Even a duplicate is represented, not suppressed by the ghost monitor. -/
theorem truth_projects (allow : Policy (Fin m) c) (s : Truth (Fin m) c) (a : Command m) :
    Prod.map id Truth.store (truthRow allow s a) = row allow s.store a := by
  cases a <;> unfold truthRow row <;> split <;> simp [record]
  split <;> simp [identity]

theorem step_exact (allow : Policy (Fin m) c) (s : Truth (Fin m) c) (a : Command m) :
    (source allow).step s.store a o t ↔
      ∃ u, (truthSource allow).step s a o u ∧ u.store = t := by
  change row allow s.store a = (o,t) ↔ ∃ u, truthRow allow s a = (o,u) ∧ u.store = t
  rw [← truth_projects allow s a]
  constructor
  · intro h
    have reply : (truthRow allow s a).1 = o := congrArg Prod.fst h
    exact ⟨(truthRow allow s a).2, Prod.ext reply rfl, congrArg Prod.snd h⟩
  · rintro ⟨u,edge,rfl⟩
    rw [edge]
    rfl

def DuplicateFree (allow : Policy (Fin m) c) : Prop :=
  ∀ s word i t, Core3.StepTrace (truthSource allow).step initialTruth word s →
    (truthSource allow).step s (.submit i) .processed t → s.ever i = false

/-- At positive capacity, the empty list itself certifies no earlier
processing in this no-reset source. Refusing subsequent misses is allowed. -/
def emptyOnly : Policy ID c := fun s _ => s.val.isEmpty

private theorem processed_needs_empty {s : Truth (Fin m) c}
    (edge : (truthSource emptyOnly).step s (.submit i) .processed t) : s.store.val = [] := by
  have obs : (row emptyOnly s.store (.submit i)).1 = .processed := congrArg Prod.fst edge
  cases hs : status s.store i with
  | retained => simp [row, identity, hs] at obs
  | unknown =>
    by_cases he : s.store.val = [] <;> simp [row, identity, hs, emptyOnly, he] at obs
    exact he

private theorem empty_cut_fresh {s : Truth (Fin m) (c+1)}
    (path : Core3.StepTrace (truthSource emptyOnly).step start word s)
    (initialLaw : start.store.val = [] → ∀ j, start.ever j = false) :
    s.store.val = [] → ∀ j, s.ever j = false := by
  induction path with
  | nil => exact initialLaw
  | @cons prior next _ a o _ edge _ ih =>
    apply ih
    change truthRow emptyOnly prior a = (o,next) at edge
    have reply : (row emptyOnly prior.store a).1 = o := congrArg Prod.fst edge
    have step : (if o = .processed then record prior (identity a) else prior) = next := by
      simpa only [truthRow, reply] using congrArg Prod.snd edge
    subst next
    cases o with
    | unknown | retained => exact initialLaw
    | processed => simp [record, remember]

theorem empty_only_duplicate_free (m c : Nat) :
    DuplicateFree (m := m) (c := c+1) emptyOnly :=
  fun _ _ _ _ path edge => empty_cut_fresh path (fun _ _ => rfl) (processed_needs_empty edge) _

/-- Counterexample to both unrestricted claims: this policy does execute on
a reachable miss, and no history of this source can duplicate an effect. -/
theorem safe_execution_on_a_miss (c : Nat) (i : Fin m) :
    i ∉ (initialTruth (ID := Fin m) (c := c+1)).store.val ∧
    (truthSource (c := c+1) emptyOnly).step initialTruth (.submit i) .processed (record initialTruth i) ∧
    DuplicateFree (m := m) (c := c+1) emptyOnly := by
  exact ⟨List.not_mem_nil,rfl,empty_only_duplicate_free m c⟩

/-- Stronger preparation test: even independent processing histories cannot
turn an under-full miss into a duplicate in a take-only, no-reset store. -/
theorem underfull_miss_is_fresh {xs : List ID} {i : ID}
    (underfull : (runStore c xs).val.length < c) (miss : i ∉ (runStore c xs).val) :
    i ∉ xs := by
  rw [runStore_recent, List.length_take, List.length_reverse] at underfull
  have le : xs.length ≤ c := Nat.le_of_not_gt fun large => by
    rw [Nat.min_eq_left large.le] at underfull
    exact Nat.lt_irrefl c underfull
  rw [runStore_recent, List.take_of_length_le (by simpa using le)] at miss
  simpa using miss

/-- With an independent fresh-receipt preparation interface and no resets,
each full-store miss has two possible histories, one a duplicate. -/
theorem full_miss_collision (s : Store ID c) (full : s.val.length = c) (i : ID) (miss : i ∉ s.val)
    (distinct : s.val.Nodup) :
    ∃ xs ys : List ID, xs.Nodup ∧ ys.Nodup ∧ i ∉ xs ∧ i ∈ ys ∧
      runStore c xs = s ∧ runStore c ys = s := by
  refine ⟨s.val.reverse,i :: s.val.reverse,by simpa using distinct,?_,by simpa using miss,
    List.mem_cons_self,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨by simpa using miss,by simpa using distinct⟩
  · apply Subtype.ext
    rw [runStore_recent,List.reverse_reverse,List.take_of_length_le full.le]
  · rw [prepend_forgotten _ _ (by simpa using full.ge)]
    apply Subtype.ext
    rw [runStore_recent,List.reverse_reverse,List.take_of_length_le full.le]

/-- An independent preparation is a list of genuinely fresh receipts. It is
not a prefix whose effects must all have been authorized by `allow`. -/
def SafeOnPreparedCuts (allow : Policy ID c) : Prop :=
  ∀ xs : List ID, xs.Nodup → ∀ i, i ∉ (runStore c xs).val →
    allow (runStore c xs) i = true → i ∉ xs

theorem prepared_tradeoff (allow : Policy ID c) :
    SafeOnPreparedCuts allow ↔
      ∀ s : Store ID c, s.val.length = c → s.val.Nodup → ∀ i, i ∉ s.val → allow s i = false := by
  constructor
  · intro safe s full distinct i miss
    obtain ⟨_,ys,_,fresh,_,seen,_,eq⟩ := full_miss_collision s full i miss distinct
    cases h : allow s i
    · rfl
    · exact False.elim (safe ys fresh i (eq.symm ▸ miss) (eq.symm ▸ h) seen)
  · intro refuse xs fresh i miss executes
    by_cases under : (runStore c xs).val.length < c
    · exact underfull_miss_is_fresh under miss
    · have full := Nat.le_antisymm (runStore c xs).property (Nat.le_of_not_gt under)
      have distinct : (runStore c xs).val.Nodup := by
        rw [runStore_recent]
        exact (List.nodup_reverse.mpr fresh).take
      rw [refuse _ full distinct i miss] at executes
      cases executes

private def Represents (s : Truth ID c) (xs : List ID) : Prop :=
  s.store = runStore c xs ∧ ∀ i, s.ever i = true ↔ i ∈ xs

private theorem initial_represents : Represents (initialTruth (ID := ID) (c := c)) [] := by
  exact ⟨rfl, fun _ => by simp [initialTruth]⟩

private theorem record_represents [DecidableEq ID] (h : Represents s xs) (i : ID) :
    Represents (record s i) (xs ++ [i]) := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [record, runStore, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h.1]
    rfl
  · by_cases same : j = i <;> simp [record, same, h.2 j]

private theorem fresh_iff {s : Truth ID c} (h : Represents s xs) (i : ID) :
    s.ever i = false ↔ i ∉ xs := by
  cases e : s.ever i <;> simp [← h.2 i, e]

private theorem submit_miss (allow : Policy (Fin m) c) (s : Truth (Fin m) c)
    (miss : i ∉ s.store.val) :
    truthRow allow s (.submit i) =
      if allow s.store i then (.processed,record s i) else (.unknown,s) := by
  have hs := (classifies_iff s.store i .unknown).mpr miss
  cases e : allow s.store i <;> simp [truthRow, row, identity, hs, e]

private theorem effect_case (allow : Policy (Fin m) c) (s : Truth (Fin m) c)
    (edge : (truthSource allow).step s a o t) :
    (o ≠ .processed ∧ t = s) ∨
      (∃ i, a = .submit i ∧ i ∉ s.store.val ∧ allow s.store i = true ∧
        o = .processed ∧ t = record s i) := by
  change truthRow allow s a = (o,t) at edge
  cases a with
  | probe i =>
    cases hs : status s.store i <;> simp [truthRow,row,identity,hs] at edge <;>
      obtain ⟨rfl,rfl⟩ := edge <;> exact .inl ⟨by decide,rfl⟩
  | submit i =>
    cases hs : status s.store i with
    | retained =>
      obtain ⟨rfl,rfl⟩ := (by simpa [truthRow,row,identity,hs] using edge :
        Obs.retained = o ∧ s = t)
      exact .inl ⟨by decide,rfl⟩
    | unknown =>
      have miss := (classifies_iff s.store i .unknown).mp hs
      rw [submit_miss allow s miss] at edge
      cases h : allow s.store i <;> simp [h] at edge <;> obtain ⟨rfl,rfl⟩ := edge
      · exact .inl ⟨by decide,rfl⟩
      · exact .inr ⟨i,rfl,miss,h,rfl,rfl⟩

/-- Preparation receipts are separate participant steps, not commands whose
freshness the bounded store can verify. They may interleave with submits. -/
inductive History (allow : Policy (Fin m) c) : Truth (Fin m) c → Prop where
  | initial : History allow initialTruth
  | receipt : History allow s → HistoryStep s (.processed i) t → History allow t
  | request : History allow s → (truthSource allow).step s a o t → History allow t

private theorem represents_history (allow : Policy (Fin m) c) (h : History allow s) :
    ∃ xs, Represents s xs := by
  induction h with
  | initial => exact ⟨[],initial_represents⟩
  | receipt _ edge ih =>
    obtain ⟨xs,hx⟩ := ih
    cases edge
    exact ⟨_,record_represents hx _⟩
  | request _ edge ih =>
    obtain ⟨xs,hx⟩ := ih
    rcases effect_case allow _ edge with ⟨_,rfl⟩ | ⟨i,_,_,_,_,rfl⟩
    · exact ⟨xs,hx⟩
    · exact ⟨_,record_represents hx i⟩

private theorem prepare (allow : Policy (Fin m) c) (xs : List (Fin m)) (fresh : xs.Nodup) :
    ∃ s, History allow s ∧ Represents s xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨initialTruth,.initial,initial_represents⟩
  | append_singleton xs i ih =>
    have h := List.nodup_append.mp fresh
    obtain ⟨s,hs,hx⟩ := ih h.1
    have miss : i ∉ xs := fun present => h.2.2 i present i List.mem_cons_self rfl
    exact ⟨record s i,.receipt hs (.receipt ((fresh_iff hx i).mpr miss)),record_represents hx i⟩

theorem underfull_fresh (allow : Policy (Fin m) c) (hist : History allow s)
    (miss : i ∉ s.store.val) (short : s.store.val.length < c) : s.ever i = false := by
  obtain ⟨xs,hx⟩ := represents_history allow hist
  exact (fresh_iff hx i).mpr (underfull_miss_is_fresh (hx.1 ▸ short) (hx.1 ▸ miss))

theorem underfull_processes_fresh (allow : Policy (Fin m) c) (hist : History allow s)
    (miss : i ∉ s.store.val) (short : s.store.val.length < c) (yes : allow s.store i = true) :
    s.ever i = false ∧ (truthSource allow).step s (.submit i) .processed (record s i) ∧
      (record s i).store.val = i :: s.store.val := by
  refine ⟨underfull_fresh allow hist miss short, ?_, ?_⟩
  · change truthRow allow s (.submit i) = _
    rw [submit_miss allow s miss, yes]
    rfl
  · exact List.take_of_length_le (Nat.succ_le_of_lt short)

/-- A full distinct list with a miss has an actual preparation/source run
on which executing that miss processes a previously processed identity. -/
theorem full_processes_duplicate (allow : Policy (Fin m) c) (store : Store (Fin m) c)
    (full : store.val.length = c) (distinct : store.val.Nodup) (miss : i ∉ store.val)
    (yes : allow store i = true) :
    ∃ s, History allow s ∧ s.store = store ∧ s.ever i = true ∧
      (truthSource allow).step s (.submit i) .processed (record s i) := by
  obtain ⟨_,xs,_,fresh,_,seen,_,hs⟩ := full_miss_collision store full i miss distinct
  obtain ⟨s,hist,hx⟩ := prepare allow xs fresh
  have eq := hx.1.trans hs
  refine ⟨s,hist,eq,(hx.2 i).mpr seen,?_⟩
  change truthRow allow s (.submit i) = _
  rw [submit_miss allow s (eq.symm ▸ miss), eq, yes]
  rfl

def DuplicateFreeWithReceipts (allow : Policy (Fin m) c) : Prop :=
  ∀ s i t, History allow s → (truthSource allow).step s (.submit i) .processed t → s.ever i = false

theorem full_miss_dichotomy (allow : Policy (Fin m) c) :
    DuplicateFreeWithReceipts allow ↔
      ∀ store : Store (Fin m) c, store.val.length = c → store.val.Nodup →
        ∀ i, i ∉ store.val → allow store i = false := by
  constructor
  · intro safe store full distinct i miss
    cases e : allow store i
    · rfl
    · obtain ⟨s,hist,_,seen,edge⟩ := full_processes_duplicate allow store full distinct miss e
      exact False.elim (Bool.noConfusion (seen.symm.trans (safe s i _ hist edge)))
  · intro refuse
    have good : ∀ s, History allow s → ∃ xs, xs.Nodup ∧ Represents s xs := by
      intro s hist
      induction hist with
      | initial => exact ⟨[],List.nodup_nil,initial_represents⟩
      | receipt _ edge ih =>
        obtain ⟨xs,distinct,hx⟩ := ih
        cases edge with
        | receipt fresh =>
          exact ⟨_,List.nodup_append.mpr ⟨distinct,by simp,
            fun j hj k hk eq => by simp at hk; exact (fresh_iff hx _).mp fresh (eq.trans hk ▸ hj)⟩,
            record_represents hx _⟩
      | request _ edge ih =>
        obtain ⟨xs,distinct,hx⟩ := ih
        rcases effect_case allow _ edge with ⟨_,rfl⟩ | ⟨i,_,miss,yes,_,rfl⟩
        · exact ⟨xs,distinct,hx⟩
        · have safe := (prepared_tradeoff allow).mpr refuse
          have fresh := safe xs distinct i (hx.1 ▸ miss) (hx.1 ▸ yes)
          exact ⟨_,List.nodup_append.mpr ⟨distinct,by simp,
            fun j hj k hk eq => by simp at hk; exact fresh (eq.trans hk ▸ hj)⟩,record_represents hx i⟩
    intro s i t hist edge
    obtain ⟨xs,distinct,hx⟩ := good s hist
    rcases effect_case allow s edge with ⟨bad,_⟩ | ⟨j,e,miss,yes,_,_⟩
    · exact (bad rfl).elim
    · cases e
      exact (fresh_iff hx i).mpr ((prepared_tradeoff allow).mpr refuse xs distinct i
        (hx.1 ▸ miss) (hx.1 ▸ yes))

theorem full_miss_returns_unknown (allow : Policy (Fin m) c) (safe : DuplicateFreeWithReceipts allow)
    (s : Truth (Fin m) c) (full : s.store.val.length = c) (distinct : s.store.val.Nodup)
    (miss : i ∉ s.store.val) :
    (truthSource allow).step s (.submit i) .unknown s := by
  change truthRow allow s (.submit i) = _
  rw [submit_miss allow s miss, (full_miss_dichotomy allow).mp safe s.store full distinct i miss]
  rfl

/-- The most permissive safe miss policy on reachable stores: accept every
under-full miss and no full miss. At zero capacity every miss is full. -/
def underfullOnly : Policy ID c := fun s _ => decide (s.val.length < c)

theorem underfull_only_safe (m c : Nat) :
    DuplicateFreeWithReceipts (m := m) (c := c) underfullOnly := by
  apply (full_miss_dichotomy _).mpr
  intro store full _ _ _
  simp [underfullOnly,full]

end Processing

end SourceOracle.Contracts.Retention
