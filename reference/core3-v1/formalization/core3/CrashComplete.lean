import Progress
import Synthesis

namespace SourceOracle.Contracts.CrashComplete
open Core3 (Moore)
open Synthesis

structure Effect where
  did : Bool
  dup : Bool
  deriving DecidableEq, Repr

/-- `idempotent` is a boundary capability, not a condition on the state
carrier. An already bad state cannot be repaired by retry or readback. -/
def applyEffect (idempotent : Bool) (e : Effect) : Effect :=
  ⟨true, e.dup || (e.did && !idempotent)⟩

inductive State where
  | waiting (remaining : Nat) (effect : Effect)
  | settled (effect : Effect)
  deriving DecidableEq, Repr

def State.effect : State → Effect
  | .waiting _ e | .settled e => e

inductive Command where
  | retry | readback
  deriving DecidableEq, Repr

inductive Obs where
  | reply | timeout | readback (did : Bool)
  deriving DecidableEq, Repr

/-- A Boolean final report asserts either `done` or `notDone`. -/
abbrev Diagnosis := Bool

private def retryRows (idempotent : Bool) (n : Nat) (e : Effect) : List (Obs × State) :=
  let after := applyEffect idempotent e
  (.reply,.settled after) :: (.timeout,.waiting n e) ::
    (if e = after then [] else [(.timeout,.waiting n after)])

/-- The initiating attempt has quiesced at the ambiguous cut. Each retry
can time out before or after effect application. Authoritative readback
observes the durable bit without applying and can run before exhaustion. -/
inductive Step (idempotent : Bool) : State → Command → Obs → State → Prop where
  | reply : Step idempotent (.waiting (n+1) e) .retry .reply (.settled (applyEffect idempotent e))
  | pre : Step idempotent (.waiting (n+1) e) .retry .timeout (.waiting n e)
  | post : Step idempotent (.waiting (n+1) e) .retry .timeout (.waiting n (applyEffect idempotent e))
  | read : Step idempotent (.waiting n e) .readback (.readback e.did) (.settled e)

def Permitted : State → Command → Prop
  | .waiting (_+1) _, .retry | .waiting _ _, .readback => True
  | _, _ => False

def Truth : State → Diagnosis → Prop
  | .settled e, report => e.dup = false ∧ report = e.did
  | _, _ => False

def source (idempotent : Bool) : TermSource State Command Obs Diagnosis :=
  ⟨⟨Step idempotent, Permitted⟩, Truth⟩

def table (idempotent : Bool) : TermEnum State Command Obs Diagnosis where
  successors
    | .waiting (n+1) e, .retry => retryRows idempotent n e
    | .waiting _ e, .readback => [(.readback e.did,.settled e)]
    | _, _ => []
  permitted
    | .waiting (_+1) _, .retry | .waiting _ _, .readback => true
    | _, _ => false
  terminal
    | .settled e, report => !e.dup && decide (report = e.did)
    | _, _ => false

private theorem mem_retryRows {idempotent : Bool} {n : Nat} {e : Effect} {o : Obs} {t : State} :
    (o,t) ∈ retryRows idempotent n e ↔ Step idempotent (.waiting (n+1) e) .retry o t := by
  constructor
  · intro edge
    rcases List.mem_cons.mp edge with hit | fault
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      exact .reply
    · rcases List.mem_cons.mp fault with first | second
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
        exact .pre
      · split at second
        · cases second
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp second)
          exact .post
  · intro edge
    cases edge with
    | reply => exact List.mem_cons_self
    | pre => exact List.mem_cons_of_mem _ List.mem_cons_self
    | post =>
      apply List.mem_cons_of_mem
      by_cases same : e = applyEffect idempotent e
      · exact List.mem_cons.mpr (.inl (congrArg (fun b => (Obs.timeout, State.waiting n b)) same.symm))
      · exact List.mem_cons_of_mem _ ((ite_eq_right same).symm ▸ List.mem_cons_self)

theorem corresponds (idempotent : Bool) : TermCorresponds (source idempotent) (table idempotent) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s a o t
    change (o,t) ∈ (table idempotent).successors s a ↔ Step idempotent s a o t
    cases s with
    | settled => exact ⟨(fun h => by cases a <;> cases h), (fun h => by cases h)⟩
    | waiting n e =>
      cases a with
      | retry =>
        cases n with
        | zero => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | succ => exact mem_retryRows
      | readback =>
        have rows : (table idempotent).successors (.waiting n e) .readback =
            [(.readback e.did,.settled e)] := by cases n <;> rfl
        rw [rows]
        constructor
        · intro h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
          exact .read
        · intro h
          cases h
          exact List.mem_cons_self
  · intro s a
    cases s with
    | settled => cases a <;> simp [table, source, Permitted]
    | waiting n => cases n <;> cases a <;> simp [table, source, Permitted]
  · intro s d
    cases s with
    | waiting => simp [table, source, Truth]
    | settled e => simp [table, source, Truth]

private def effects : List Effect := [⟨false,false⟩,⟨true,false⟩,⟨false,true⟩,⟨true,true⟩]
private theorem mem_effects (e : Effect) : e ∈ effects := by
  obtain ⟨did,dup⟩ := e
  cases did <;> cases dup <;> simp [effects]

def states (r : Nat) : List State := effects.map .settled ++
  (List.finRange (r+1)).flatMap (fun i => effects.map (.waiting i.val))

private theorem settled_mem (e : Effect) : .settled e ∈ states r :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e,mem_effects e,rfl⟩)

private theorem waiting_mem (h : n ≤ r) (e : Effect) : .waiting n e ∈ states r := by
  let i : Fin (r+1) := ⟨n,Nat.lt_succ_of_le h⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_map.mpr ⟨e,mem_effects e,rfl⟩⟩)

private theorem waiting_le (h : .waiting n e ∈ states r) : n ≤ r := by
  rcases List.mem_append.mp h with hs | hw
  · obtain ⟨_,_,he⟩ := List.mem_map.mp hs; cases he
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,_,he⟩ := List.mem_map.mp hi
    cases he
    exact Nat.le_of_lt_succ i.isLt

theorem closed (idempotent : Bool) (r : Nat) (menu : List Command) :
    ClosedStates (table idempotent).toEnumeration (states r) menu := by
  rintro s hs a _ ⟨o,t⟩ edge
  have h := (corresponds idempotent).1.1 .. |>.mp edge
  cases h with
  | pre | post => exact waiting_mem (Nat.le_trans (Nat.le_succ _) (waiting_le hs)) _
  | reply | read => exact settled_mem _

abbrev Mode (r : Nat) := Fin (r+1) ⊕ Bool

def rank : Mode r → Nat
  | .inl i => i.val+1
  | .inr _ => 0

def controller (r : Nat) : Moore (Action Command Diagnosis) Obs (Mode r) where
  move
    | .inl i => if i.val = 0 then .cont .readback else .cont .retry
    | .inr b => .stop b
  update q o := match q,o with
    | _, .reply => .inr true
    | _, .readback b => .inr b
    | .inl i, .timeout =>
      .inl ⟨i.val-1, (Nat.sub_le ..).trans_lt i.isLt⟩
    | .inr b, _ => .inr b

def clean (b : Bool) : Effect := ⟨b,false⟩

def certificate (r : Nat) : List (State × Mode r) :=
  [(.settled (clean false),.inr false),(.settled (clean true),.inr true)] ++
  (List.finRange (r+1)).flatMap fun i =>
    [(.waiting i.val (clean false),.inl i),(.waiting i.val (clean true),.inl i)]

private theorem apply_clean (b : Bool) : applyEffect true (clean b) = clean true := by
  cases b <;> rfl

private theorem waiting_pair (i : Fin (r+1)) (b : Bool) :
    (.waiting i.val (clean b),Sum.inl i) ∈ certificate r := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by cases b <;> simp⟩

private theorem settled_pair (b : Bool) : (.settled (clean b),Sum.inr b) ∈ certificate r := by
  apply List.mem_append_left
  cases b <;> simp

private theorem rankInvariant (r : Nat) : RankInvariant (table true) (controller r) (certificate r) rank := by
  intro s q h
  rcases List.mem_append.mp h with done | waiting
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at done
    rcases done with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp waiting
    have paired : ∃ b, (s,q) = (.waiting i.val (clean b),.inl i) := by
      rcases List.mem_cons.mp hi with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,List.mem_singleton.mp h⟩
    obtain ⟨b,eq⟩ := paired
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    cases i with
    | mk n hn =>
      cases n with
      | zero =>
        change readyTest true [_] = true ∧ _
        refine ⟨rfl,?_⟩
        intro o u row
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp row)
        exact ⟨settled_pair b, Nat.zero_lt_succ _⟩
      | succ n =>
        change readyTest true (retryRows true n (clean b)) = true ∧ _
        refine ⟨rfl,?_⟩
        intro o u row
        have edge := mem_retryRows.mp row
        cases edge with
        | reply =>
          rw [apply_clean b]
          exact ⟨settled_pair true, Nat.zero_lt_succ _⟩
        | pre => exact ⟨waiting_pair ⟨n,(Nat.le_succ n).trans_lt hn⟩ b, Nat.lt_succ_self _⟩
        | post =>
          rw [apply_clean b]
          exact ⟨waiting_pair ⟨n,(Nat.le_succ n).trans_lt hn⟩ true, Nat.lt_succ_self _⟩

def earlyController : Moore (Action Command Diagnosis) Obs (Option Bool) where
  move
    | none => .cont .readback
    | some b => .stop b
  update q
    | .readback b => some b
    | _ => q

theorem early_reachesStop (idempotent : Bool) (r : Nat) (b : Bool) :
    ReachesStop (source idempotent) earlyController 1 (.waiting r (clean b)) none := by
  refine .cont rfl ⟨by cases r <;> trivial,_,_,Step.read⟩ ?_
  intro o t edge
  change Step idempotent (.waiting r (clean b)) .readback o t at edge
  cases edge
  exact .stop rfl ⟨rfl,rfl⟩

theorem early_optimal (idempotent : Bool) (ctl : Moore (Action Command Diagnosis) Obs M)
    (run : ReachesStop (source idempotent) ctl k (.waiting r e) q) : 1 ≤ k := by
  cases run with
  | stop _ truth => exact False.elim truth
  | cont => exact Nat.succ_le_succ (Nat.zero_le _)

private def ExhaustionGate : State → Command → Prop
  | .waiting (_+1) _, .readback => False
  | _, _ => True

def exhaustionSource (idempotent : Bool) : TermSource State Command Obs Diagnosis where
  step s a o t := ExhaustionGate s a ∧ Step idempotent s a o t
  permitted s a := ExhaustionGate s a ∧ Permitted s a
  terminal := Truth

theorem exhaustion_reachesStop (r : Nat) (i : Fin (r+1)) (b : Bool) :
    ReachesStop (exhaustionSource true) (controller r) (i.val+1)
      (.waiting i.val (clean b)) (.inl i) := by
  obtain ⟨n,hn⟩ := i
  induction n generalizing b with
  | zero =>
    refine .cont rfl ⟨⟨trivial,trivial⟩,_,_,trivial,Step.read⟩ ?_
    rintro o t ⟨_,edge⟩
    cases edge
    exact .stop rfl ⟨rfl,rfl⟩
  | succ n ih =>
    refine .cont rfl ⟨⟨trivial,trivial⟩,_,_,trivial,Step.pre⟩ ?_
    rintro o t ⟨_,edge⟩
    cases edge with
    | pre => exact ih b (Nat.lt_trans (Nat.lt_succ_self _) hn)
    | post =>
      rw [apply_clean b]
      exact ih true (Nat.lt_trans (Nat.lt_succ_self _) hn)
    | reply =>
      rw [apply_clean b]
      exact .stop rfl ⟨rfl,rfl⟩

/-- A pre-effect timeout can consume each credit, independently of the
controller's memory. No truthful stop is allowed from a waiting state. -/
theorem exhaustion_optimal (ctl : Moore (Action Command Diagnosis) Obs M)
    (run : ReachesStop (exhaustionSource idempotent) ctl k (.waiting r e) q) : r+1 ≤ k := by
  induction r generalizing k q with
  | zero =>
    cases run with
    | stop _ truth => exact False.elim truth
    | cont => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ r ih =>
    cases run with
    | stop _ truth => exact False.elim truth
    | @cont k' _ _ a _ ready next =>
      cases a with
      | readback => exact False.elim ready.1.1
      | retry => exact Nat.succ_le_succ (ih (next .timeout _ ⟨trivial,Step.pre⟩))

/-- With no readback, even allowing a lucky correct guess at the waiting
cut cannot produce a common definite and duplicate-free controller. -/
def blindSource : TermSource State Command Obs Diagnosis where
  step s a o t := a = .retry ∧ Step false s a o t
  permitted s a := a = .retry ∧ Permitted s a
  terminal s b := s.effect.dup = false ∧ b = s.effect.did

theorem blind_no_definite (ctl : Moore (Action Command Diagnosis) Obs M) (q : M) (r k : Nat) :
    ¬ ∀ b, ReachesStop blindSource ctl k (.waiting (r+1) (clean b)) q := by
  intro good
  have no := reachesStop_terminalSafe (good false) 0 _ _ (.here 0 _ _)
  have yes := reachesStop_terminalSafe (good true) 0 _ _ (.here 0 _ _)
  cases move : ctl.move q with
  | stop b =>
    rw [move] at no yes
    exact Bool.noConfusion (no.2.symm.trans yes.2)
  | cont a =>
    rw [move] at yes
    have cmd : a = .retry := yes.1.1
    subst a
    have bad := reachesStop_terminalSafe (good true) 1 _ _
      (.next move ⟨rfl,Step.reply⟩ (.here 0 _ _))
    cases after : ctl.move (ctl.update q .reply) with
    | stop report => rw [after] at bad; cases bad.1
    | cont a => rw [after] at bad; exact bad.1.2

theorem retry_breaks_definite (ctl : Moore (Action Command Diagnosis) Obs M)
    (move : ctl.move q = .cont .retry) (r k : Nat) :
    ¬ ReachesStop (source false) ctl k (.waiting (r+1) (clean true)) q := by
  intro run
  have bad := reachesStop_terminalSafe run 1 _ _ (.next move Step.reply (.here 0 _ _))
  cases after : ctl.move (ctl.update q .reply) with
  | stop report => rw [after] at bad; cases bad.1
  | cont a => rw [after] at bad; exact bad.1

theorem retry_duplicate_path (ctl : Moore (Action Command Diagnosis) Obs M)
    (move : ctl.move q = .cont .retry) (r : Nat) :
    TerminalPath (source false) ctl 1 (.waiting (r+1) (clean true)) q
      (.settled ⟨true,true⟩) (ctl.update q .reply) :=
  .next move Step.reply (.here 0 _ _)

def start (r : Nat) : List State := [.waiting r (clean false),.waiting r (clean true)]
def initialMode (r : Nat) : Mode r := .inl ⟨r,Nat.lt_succ_self r⟩

theorem accepted (r : Nat) :
    certifyRankInitial (table true) (controller r) (certificate r) rank (start r) (initialMode r) = true := by
  refine certifyRankInitial_iff.mpr ⟨by simp [start],?_,rankInvariant r⟩
  intro s hs
  simp [start] at hs
  rcases hs with rfl | rfl
  exacts [waiting_pair ⟨r,Nat.lt_succ_self r⟩ false,waiting_pair ⟨r,Nat.lt_succ_self r⟩ true]

theorem reachesStop (r : Nat) (s : State) (h : s ∈ start r) :
    ReachesStop (source true) (controller r) (r+1) s (initialMode r) :=
  certifyRankInitial_sound (corresponds true) (accepted r) s h

theorem no_duplicate {s q} (h : (s,q) ∈ certificate r) : s.effect.dup = false := by
  rcases List.mem_append.mp h with done | waiting
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at done
    rcases done with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp waiting
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

theorem step_no_duplicate (edge : Step true s a o t) (safe : s.effect.dup = false) :
    t.effect.dup = false := by
  cases edge <;> simpa [State.effect, applyEffect] using safe

theorem no_duplicate_on_path (path : TerminalPath (source true) ctl n s q t p)
    (safe : s.effect.dup = false) : t.effect.dup = false := by
  induction path with
  | here => exact safe
  | next _ step _ ih => exact ih (step_no_duplicate step safe)

/-- Disabling the boundary capability actually makes the duplicate state reachable. -/
theorem non_idempotent_duplicate :
    Step false (.waiting 1 ⟨true,false⟩) .retry .reply (.settled ⟨true,true⟩) := .reply

#eval ((states 2).length, rank (initialMode 2),
  certifyRankInitial (table true) (controller 2) (certificate 2) rank (start 2) (initialMode 2))

end SourceOracle.Contracts.CrashComplete
