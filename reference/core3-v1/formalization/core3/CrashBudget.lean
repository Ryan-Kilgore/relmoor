import Progress
import Synthesis

namespace SourceOracle.Contracts.RetryBudget
open Core3 (Moore)
open Synthesis

inductive State where
  | waiting (remaining : Nat) (did : Bool)
  | confirmed
  deriving DecidableEq, Repr

inductive Obs where
  | reply | timeout | budgetExhausted
  deriving DecidableEq, Repr

inductive Diagnosis where
  | done | unknown
  deriving DecidableEq, Repr

private def cutReply (left : Nat) : Obs := if left = 0 then .budgetExhausted else .timeout

/-- The durable effect bit describes one stable request at an idempotent sink.
A pre-effect fault leaves it alone; an application sets it, even on reply loss. -/
inductive Step : State → Unit → Obs → State → Prop where
  | pre {n b} : Step (.waiting (n+1) b) () (cutReply n) (.waiting n b)
  | post {n b} : Step (.waiting (n+1) b) () (cutReply n) (.waiting n true)
  | reply {n b} : Step (.waiting (n+1) b) () .reply .confirmed

inductive Permitted : State → Prop where
  | retry {n b} : Permitted (.waiting (n+1) b)

inductive Truth : State → Diagnosis → Prop where
  | done : Truth .confirmed .done
  | unknown {b} : Truth (.waiting 0 b) .unknown

def source : TermSource State Unit Obs Diagnosis := ⟨⟨Step, fun s _ => Permitted s⟩, Truth⟩

def table : TermEnum State Unit Obs Diagnosis where
  successors
    | .waiting (n+1) false, _ =>
        [(cutReply n,.waiting n false),(cutReply n,.waiting n true),(.reply,.confirmed)]
    | .waiting (n+1) true, _ => [(cutReply n,.waiting n true),(.reply,.confirmed)]
    | _, _ => []
  permitted
    | .waiting (_+1) _, _ => true
    | _, _ => false
  terminal
    | .confirmed, .done | .waiting 0 _, .unknown => true
    | _, _ => false

theorem corresponds : TermCorresponds source table := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s a o t
    constructor
    · intro edge
      cases a
      cases s with
      | confirmed => simp [table] at edge
      | waiting n b =>
        cases n with
        | zero => simp [table] at edge
        | succ n =>
          cases b <;> simp [table] at edge
          · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            exacts [.pre,.post,.reply]
          · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            exacts [.pre,.reply]
    · intro edge
      cases edge <;> cases ‹Bool› <;> simp [table]
  · intro s a
    cases s with
    | confirmed => exact ⟨(fun h => by cases h),fun h => by cases h⟩
    | waiting n b =>
      cases n with
      | zero => exact ⟨(fun h => by cases h),fun h => by cases h⟩
      | succ => exact ⟨fun _ => .retry,fun _ => rfl⟩
  · intro s d
    have impossible {p q} (hp : ¬ p) (hq : ¬ q) : p ↔ q :=
      ⟨fun h => (hp h).elim,fun h => (hq h).elim⟩
    cases s with
    | confirmed =>
      cases d with
      | done => exact ⟨fun _ => .done,fun _ => rfl⟩
      | unknown => exact impossible (fun h => by cases h) (fun h => by cases h)
    | waiting n b =>
      cases n <;> cases d <;> first
        | exact ⟨fun _ => .unknown,fun _ => rfl⟩
        | exact impossible (fun h => by cases h) (fun h => by cases h)

/-- The budget is copied into the controller but the durable effect bit is not. -/
abbrev Mode (r : Nat) := Option (Fin (r+1))

def certificate (r : Nat) : List (State × Mode r) :=
  (.confirmed,none) :: (List.finRange (r+1)).flatMap fun i =>
    [(.waiting i.val false,some i),(.waiting i.val true,some i)]

private theorem mem_certificate (s : State) (q : Mode r) :
    (s,q) ∈ certificate r ↔ match s,q with
      | .confirmed, none => True
      | .waiting n _, some i => n = i.val
      | _, _ => False := by
  cases s <;> cases q <;> (try cases ‹Bool›) <;> simp [certificate, and_comm, eq_comm]

def states (r : Nat) : List State := (certificate r).map Prod.fst

private theorem waiting_mem (b : Bool) (h : n ≤ r) : .waiting n b ∈ states r :=
  List.mem_map.mpr ⟨(.waiting n b,some ⟨n,Nat.lt_succ_of_le h⟩), (mem_certificate ..).mpr rfl,rfl⟩

private theorem waiting_bound (h : .waiting n b ∈ states r) : n ≤ r := by
  obtain ⟨⟨s,q⟩,h,rfl⟩ := List.mem_map.mp h
  cases q with
  | none => have bad : False := (mem_certificate ..).mp h; contradiction
  | some i => exact ((mem_certificate ..).mp h : n = i.val) ▸ Nat.le_of_lt_succ i.isLt

theorem closed (r : Nat) : ClosedStates table.toEnumeration (states r) [()] := by
  rintro s hs ⟨⟩ _ ⟨o,t⟩ edge
  have step := (corresponds.1.1 s () o t).mp edge
  cases step with
  | pre | post => exact waiting_mem _ (Nat.le_trans (Nat.le_succ _) (waiting_bound hs))
  | reply => exact List.mem_cons_self

def start (r : Nat) : List State := [.waiting r false,.waiting r true]
def initialMode (r : Nat) : Mode r := some ⟨r,Nat.lt_succ_self r⟩
def rank (q : Mode r) : Nat := q.elim 0 Fin.val

/-- Direct synthesis for this family: the remaining retry allowance is an
observable countdown, so no belief fixed point is needed. -/
def synthesize (r : Nat) : Moore (Action Unit Diagnosis) Obs (Mode r) where
  move q := match q with
    | none => .stop .done
    | some i => if i.val = 0 then .stop .unknown else .cont ()
  update q o := match q,o with
    | some i, .timeout | some i, .budgetExhausted =>
      some ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩
    | _, _ => none

private theorem rankInvariant (r : Nat) : RankInvariant table (synthesize r) (certificate r) rank := by
  intro s q h
  have hi := (mem_certificate s q).mp h
  cases s <;> cases q <;> try contradiction
  case confirmed.none => rfl
  case waiting.some n b i =>
    change n = i.val at hi
    cases n with
    | zero =>
      have move : (synthesize r).move (some i) = .stop .unknown := ite_eq_left hi.symm
      rw [move]
      rfl
    | succ n =>
      have move : (synthesize r).move (some i) = .cont () :=
        ite_eq_right (fun hz => Nat.succ_ne_zero n (hi.trans hz))
      rw [move]
      refine ⟨by cases b <;> rfl,?_⟩
      intro o t edge
      cases b <;> simp [table] at edge
      · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · cases n <;> simp [cutReply, synthesize, mem_certificate, rank, ← hi]
        · cases n <;> simp [cutReply, synthesize, mem_certificate, rank, ← hi]
        · simp [synthesize, mem_certificate, rank, ← hi]
      · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · cases n <;> simp [cutReply, synthesize, mem_certificate, rank, ← hi]
        · simp [synthesize, mem_certificate, rank, ← hi]

theorem accepted (r : Nat) :
    certifyRankInitial table (synthesize r) (certificate r) rank (start r) (initialMode r) = true := by
  refine certifyRankInitial_iff.mpr ⟨by simp [start],?_,rankInvariant r⟩
  intro s hs
  simp [start] at hs
  rcases hs with rfl | rfl <;> exact (mem_certificate ..).mpr rfl

theorem bounded_progress (r : Nat) (b : Bool) :
    ReachesStop source (synthesize r) r (.waiting r b) (initialMode r) :=
  certifyRankInitial_sound corresponds (accepted r) _ (by cases b <;> simp [start])

theorem zero_stops_unknown : (synthesize 0).move (initialMode 0) = .stop .unknown := rfl

/-- No cutoff and the same fallible idempotent retry. `none` is confirmation;
`some b` is a timeout cut, never sufficient for a permitted report here. -/
def unbounded : TermSource (Option Bool) Unit Obs Diagnosis where
  step s _ o t := ∃ b, s = some b ∧
    ((o = .timeout ∧ (t = some b ∨ t = some true)) ∨ (o = .reply ∧ t = none))
  permitted s _ := ∃ b, s = some b
  terminal s d := s = none ∧ d = .done

theorem unbounded_no_finite_rank (ctl : Moore (Action Unit Diagnosis) Obs M) (k : Nat) (m : M) (b : Bool) :
    ¬ ReachesStop unbounded ctl k (some b) m := by
  induction k generalizing m with
  | zero => intro h; cases h with | stop _ truth => cases truth.1
  | succ k ih =>
    intro h
    cases h with
    | stop _ truth => cases truth.1
    | cont _ _ next =>
      exact ih _ (next .timeout (some b) ⟨b,rfl,Or.inl ⟨rfl,Or.inl rfl⟩⟩)

#eval ((states 2).length, rank (initialMode 2),
  certifyRankInitial table (synthesize 2) (certificate 2) rank (start 2) (initialMode 2))

end SourceOracle.Contracts.RetryBudget
