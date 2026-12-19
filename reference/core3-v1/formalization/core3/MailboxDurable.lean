import Mailbox
import CrashBoundary
import ProjectedController
import MailboxCrash

namespace SourceOracle
namespace MailboxDurable
open Core3 (Moore)
open Mailbox (Store State Cmd Event)

abbrev Dur := Store
abbrev Vol := Bool
abbrev Obs := Option Mailbox.Obs
abbrev World := Dur × Vol

private def pack (s : Store) : State := (s, (), ())

private theorem pack_project (s : State) : pack s.1 = s := by
  rcases s with ⟨s, ⟨⟩, ⟨⟩⟩
  rfl

/-- The normal operation is exactly the shared mailbox operation. A normal
reply fills the volatile cache; a crash clears only that cache. -/
def baseSource (B R : Nat) (offers : List Event) : TermSource World Cmd Mailbox.Obs State where
  step s a o t := (Mailbox.termSource B R offers).step (pack s.1) a o (pack t.1) ∧ t.2 = true
  permitted s a := (Mailbox.termSource B R offers).permitted (pack s.1) a
  terminal s d := (Mailbox.termSource B R offers).terminal (pack s.1) d

def baseEnum (B R : Nat) (offers : List Event) : TermEnum World Cmd Mailbox.Obs State where
  successors s a := ((Mailbox.termEnum B R offers).successors (pack s.1) a).map
    fun (o,t) => (o,(t.1,true))
  permitted s a := (Mailbox.termEnum B R offers).permitted (pack s.1) a
  terminal s d := (Mailbox.termEnum B R offers).terminal (pack s.1) d

theorem baseCorresponds (B R : Nat) (offers : List Event) :
    TermCorresponds (baseSource B R offers) (baseEnum B R offers) := by
  have rows := Mailbox.termCorresponds B R offers
  refine ⟨⟨?_, fun s a => rows.1.2 (pack s.1) a⟩, fun s d => rows.2 (pack s.1) d⟩
  intro s a o t
  change ((o,t) ∈ ((Mailbox.termEnum B R offers).successors (pack s.1) a).map
    (fun (o,u) => (o,(u.1,true)))) ↔
      (Mailbox.termSource B R offers).step (pack s.1) a o (pack t.1) ∧ t.2 = true
  rw [List.mem_map, ← rows.1.1]
  constructor
  · rintro ⟨⟨o', u⟩, mem, eq⟩
    have obs : o' = o := congrArg Prod.fst eq
    have state : (u.1,true) = t := congrArg Prod.snd eq
    have durable : u.1 = t.1 := congrArg Prod.fst state
    have cache : t.2 = true := (congrArg Prod.snd state).symm
    rw [← durable, pack_project, ← obs]
    exact ⟨mem, cache⟩
  · rintro ⟨mem, cache⟩
    exact ⟨(o, pack t.1), mem, Prod.ext rfl (Prod.ext rfl cache.symm)⟩

def source (B R : Nat) (offers : List Event) : TermSource World Cmd Obs State :=
  envCrashTermSource (baseSource B R offers) false

def enumeration (B R : Nat) (offers : List Event) : TermEnum World Cmd Obs State :=
  envCrashTermEnum (baseEnum B R offers) false

theorem termCorresponds (B R : Nat) (offers : List Event) :
    TermCorresponds (source B R offers) (enumeration B R offers) :=
  envCrash_termCorresponds (baseCorresponds B R offers) false

theorem crash_preserves_store {B R : Nat} {offers : List Event} {s t : World} {a : Cmd} {id : Nat}
    (crash : (source B R offers).step s a none t) :
    t.1 = s.1 ∧ t.2 = false ∧
      Mailbox.occRank id t.1.2 = Mailbox.occRank id s.1.2 ∧
      (Mailbox.pendingStore id t.1 ↔ Mailbox.pendingStore id s.1) := by
  change t = (s.1, false) at crash
  subst t
  exact ⟨rfl, rfl, rfl, Iff.rfl⟩

theorem accepted_work_not_lost_on_envCrash {B R : Nat} {offers : List Event}
    {s t : World} {a : Cmd} {id : Nat} (pending : Mailbox.pendingStore id s.1)
    (crash : (source B R offers).step s a none t) :
    Mailbox.pendingStore id t.1 ∧ t.1 = s.1 ∧
      Mailbox.occRank id t.1.2 = Mailbox.occRank id s.1.2 ∧ t.2 = false := by
  have h := crash_preserves_store (id := id) crash
  exact ⟨h.2.2.2.mpr pending, h.1, h.2.2.1, h.2.1⟩

/-- Existing status decisions remain disjoint and persist across every normal
operation and crash. The normal case reuses the shared-mailbox status law. -/
theorem durable_safety {B R : Nat} {offers : List Event}
    {ctl : Moore (Action Cmd State) Obs M} {n s m t q}
    (path : TerminalPath (source B R offers) ctl n s m t q)
    (init : MailboxCrash.consistent s.1.1) :
    MailboxCrash.consistent t.1.1 ∧ s.1.1.1 ⊆ t.1.1.1 ∧ s.1.1.2 ⊆ t.1.1.2 := by
  apply envCrash_durable_invariant_terminalPath (src := baseSource B R offers)
    (I := fun d => MailboxCrash.consistent d.1 ∧ s.1.1.1 ⊆ d.1.1 ∧ s.1.1.2 ⊆ d.1.2)
    false ?_ path ⟨init, fun _ h => h, fun _ h => h⟩
  intro x a o y edge ⟨valid, done, gone⟩
  let c : Moore (Action Cmd State) MailboxCrash.Obs Unit :=
    ⟨fun _ => .cont a, fun _ _ => ()⟩
  have normal : (MailboxCrash.source B R offers).step x.1 a (some o) y.1 := edge.1
  have one : TerminalPath (MailboxCrash.source B R offers) c 1 x.1 () y.1 () :=
    .next rfl normal (.here 0 _ _)
  have preserved := MailboxCrash.durable_safety one valid
  exact ⟨preserved.1, fun _ h => preserved.2.1 (done h),
    fun _ h => preserved.2.2 (gone h)⟩

private theorem processing_edge {B R : Nat} {offers : List Event} {s a t id}
    (edge : (source B R offers).step s a (some (.inr (.service, .processed id))) t) :
    id ∉ s.1.1.1 ∧ id ∉ s.1.1.2 ∧ id ∈ t.1.1.1 := by
  cases a with
  | inl => exact False.elim edge.1
  | inr u =>
    have eq : (.processed id, t.1) = Mailbox.event B R s.1 .service := edge.1.1.2.1
    cases h : s.1.2 with
    | nil => simp [Mailbox.event, h] at eq
    | cons x tail =>
      cases x with
      | cancel j =>
        simp only [Mailbox.event, h] at eq
        split at eq <;> cases eq
      | work j =>
        simp only [Mailbox.event, h] at eq
        split at eq
        · cases eq
        · rename_i fresh
          have ids : id = j := Mailbox.Result.processed.inj (congrArg Prod.fst eq)
          subst j
          have state := congrArg Prod.snd eq
          change t.1 = ((id :: s.1.1.1, s.1.1.2), tail) at state
          rw [state]
          exact ⟨fun h => fresh (.inl h), fun h => fresh (.inr h), List.mem_cons_self⟩

theorem at_most_once_processing {B R : Nat} {offers : List Event}
    {ctl : Moore (Action Cmd State) Obs M} {n s a t m u q id}
    (first : (source B R offers).step s a (some (.inr (.service, .processed id))) t)
    (valid : MailboxCrash.consistent t.1.1)
    (path : TerminalPath (source B R offers) ctl n t m u q) :
    ∀ a' z, ¬ (source B R offers).step u a' (some (.inr (.service, .processed id))) z :=
  fun _ _ second => (processing_edge second).1
    ((durable_safety path valid).2.1 (processing_edge first).2.2)

theorem withdrawn_never_served {B R : Nat} {offers : List Event}
    {ctl : Moore (Action Cmd State) Obs M} {n s m t q id}
    (path : TerminalPath (source B R offers) ctl n s m t q)
    (valid : MailboxCrash.consistent s.1.1) (withdrawn : id ∈ s.1.1.2) :
    ∀ a z, ¬ (source B R offers).step t a (some (.inr (.service, .processed id))) z :=
  fun _ _ edge => (processing_edge edge).2.1 ((durable_safety path valid).2.2 withdrawn)


theorem normal_sets_cache {B R : Nat} {offers : List Event} {s t : World} {a : Cmd} {o : Mailbox.Obs}
    (edge : (source B R offers).step s a (some o) t) : t.2 = true := edge.2


/-- Every finite prefix preserves the original total queue bound. -/
theorem path_capacity (B R : Nat) (offers : List Event)
    {ctl : Moore (Action Cmd State) Obs M} {n s m t q}
    (path : TerminalPath (source B R offers) ctl n s m t q)
    (capacity : s.1.2.length ≤ B) : t.1.2.length ≤ B := by
  induction path with
  | here => exact capacity
  | @next n s t z m q a o move edge tail ih =>
    apply ih
    cases o with
    | none =>
      change t = (s.1, false) at edge
      subst t
      exact capacity
    | some o =>
      exact Mailbox.step_capacity B R offers (s := pack s.1) (t := pack t.1) capacity edge.1
def pending (id : Nat) (s : World) : Prop := Mailbox.pendingStore id s.1

def suppliedService (_ : World) (_ : Cmd) (o : Obs) (_ : World) : Prop :=
  ∃ r, o = some (.inr (.service, r))

theorem pending_supply_rank (B R id : Nat) (offers : List Event)
    {ctl : Moore (Action Cmd State) Obs M} {k s m t q}
    (path : SupplyPath (source B R offers) ctl suppliedService (pending id) k s m t q) :
    k < Mailbox.occRank id s.1.2 := by
  have start_pending {k : Nat} {s t : World} {m q : M}
      (p : SupplyPath (source B R offers) ctl suppliedService (pending id) k s m t q) :
      pending id s := by cases p <;> assumption
  induction path with
  | here hp => exact (Mailbox.occRank_pos_iff id _).mpr hp.1
  | @supplied k s t z m q a o hp move edge service tail ih =>
    have after := start_pending tail
    rcases service with ⟨reply, rfl⟩
    have drop := Mailbox.supplied_edge_rank B R id offers (s := pack s.1) (t := pack t.1)
      hp after edge.1 ⟨reply, rfl⟩
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih) drop
  | @unsupplied k s t z m q a o hp move edge notService tail ih =>
    have after := start_pending tail
    cases o with
    | none =>
      change t = (s.1, false) at edge
      subst t
      exact ih
    | some o =>
      exact Nat.lt_of_lt_of_le ih (Mailbox.edge_rank_nonincreasing B R id offers
        (s := pack s.1) (t := pack t.1) hp after edge.1)

theorem no_pending_after_B_services_across_crashes (B R id : Nat) (offers : List Event)
    {ctl : Moore (Action Cmd State) Obs M} {k s m t q}
    (capacity : s.1.2.length ≤ B) (enough : B ≤ k) :
    ¬ SupplyPath (source B R offers) ctl suppliedService (pending id) k s m t q := by
  intro path
  have strict := pending_supply_rank B R id offers path
  have upper := Mailbox.occRank_le_capacity id s.1.2 B capacity
  exact Nat.not_lt_of_ge (Nat.le_trans upper enough) strict

namespace Example

def offers : List Event := [.arrive (.work 0), .arrive (.cancel 1), .defer, .service]
def start : World := ((([], []), [.work 0]), false)

def route : Obs → Option Bool ⊕ Option (Event × Mailbox.Result)
  | none => .inr none
  | some (.inl b) => .inl (some b)
  | some (.inr e) => .inr (some e)

def left : Moore Nat (Option Bool) Unit := ⟨fun _ => 0, fun _ _ => ()⟩
def right : Moore Unit (Option (Event × Mailbox.Result)) Bool :=
  ⟨fun _ => (), fun _ o => o.isSome⟩
def scheduler : Moore (Action Bool State) Unit Unit :=
  ⟨fun _ => .cont true, fun _ _ => ()⟩
def controller : Moore (Action Cmd State) Obs (Unit × Bool × Unit) :=
  (projectedTermController left right scheduler).map id (fun _ o => route o)

def cert : List (World × (Unit × Bool × Unit)) :=
  [(([], []), [.work 0]), (([], []), [.work 0, .cancel 1]),
   (([0], []), []), (([0], []), [.cancel 1])].flatMap fun s =>
      [((s,false), ((),false,())), ((s,true), ((),true,()))]

def rank (p : World × (Unit × Bool × Unit)) : Nat := Mailbox.occRank 0 p.1.1.2
def discharged (s : World) : Bool := decide (0 ∈ s.1.1.1 ∨ 0 ∈ s.1.1.2)
def supplyB (_ : World) (_ : Cmd) (o : Obs) (_ : World) : Bool :=
  match o with | some (.inr (.service, _)) => true | _ => false

set_option maxRecDepth 4096 in
theorem terminal_certified :
    certifyTerminalInitial (enumeration 2 1 offers) controller cert [start] ((),false,()) = true := by decide

set_option maxRecDepth 4096 in
theorem obligation_certified :
    certifyObligationInitial (enumeration 2 1 offers) controller cert rank discharged supplyB
      [start] ((),false,()) = true := by decide

theorem terminal_sound (n : Nat) :
    TerminalSafe (source 2 1 offers) controller n start ((),false,()) :=
  certifyTerminalInitial_sound (termCorresponds 2 1 offers) terminal_certified
    start List.mem_cons_self n

theorem obligation_sound :
    (∀ k z q, rank (start, ((),false,())) ≤ k →
      ¬ SupplyPath (source 2 1 offers) controller
        (fun s a o t => supplyB s a o t = true)
        (fun s => ¬ discharged s = true) k start ((),false,()) z q) ∧
    (∀ n t q d, TerminalPath (source 2 1 offers) controller n start ((),false,()) t q →
      controller.move q = .stop d →
      ∃ l r u p, l + r = n ∧
        TerminalPath (source 2 1 offers) controller l start ((),false,()) u p ∧
        discharged u = true ∧
        TerminalPath (source 2 1 offers) controller r u p t q) :=
  certifyObligationInitial_sound (termCorresponds 2 1 offers)
    (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) obligation_certified
    start List.mem_cons_self

/-- The accepted receipt is behind the pending work. The crash clears the
cache, not the queue; the following service really processes the work. -/
theorem accepted_crash_service :
    let queued : World := ((([], []), [.work 0, .cancel 1]), true)
    let reset : World := ((([], []), [.work 0, .cancel 1]), false)
    let done : World := ((([0], []), [.cancel 1]), true)
    (source 2 1 offers).step start (.inr ())
      (some (.inr (.arrive (.cancel 1), .accepted))) queued ∧
    (source 2 1 offers).step queued (.inr ()) none reset ∧
    (source 2 1 offers).step reset (.inr ())
      (some (.inr (.service, .processed 0))) done ∧
    TerminalPath (source 2 1 offers) controller 3 start ((),false,()) done ((),true,()) := by
  dsimp only
  refine ⟨?_, rfl, ?_, .next
    (t := (((([], []), [MailItem.work 0, MailItem.cancel 1]), true) : World))
    (o := some (.inr (.arrive (.cancel 1), .accepted))) rfl ?_
    (.next (t := (((([], []), [MailItem.work 0, MailItem.cancel 1]), false) : World)) (o := none) rfl ?_
      (.next (t := (((([0], []), [MailItem.cancel 1]), true) : World))
        (o := some (.inr (.service, .processed 0))) rfl ?_ (.here 0 _ _)))⟩
  all_goals
    dsimp [source, envCrashTermSource, envCrashSource, baseSource, Mailbox.termSource,
      sharedComposeTermSource, sharedComposeSource, Mailbox.envSource, pack,
      Mailbox.event, Mailbox.workCount, Mailbox.cancelCount, offers, start]
  all_goals decide

/-- The fulfilled durable state admits an exact report. The ongoing
scheduler cannot promise a stop against perpetual crashes. -/
theorem fulfilled_terminal_truth :
    let done : World := ((([0], []), [.cancel 1]), true)
    (source 2 1 offers).terminal done (pack done.1) ∧
      0 ∈ done.1.1.1 ∧ discharged done = true := by
  exact ⟨rfl, by decide, by decide⟩

end Example

end MailboxDurable
end SourceOracle
