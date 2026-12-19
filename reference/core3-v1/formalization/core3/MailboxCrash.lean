import Mailbox
import CrashBoundary

namespace SourceOracle
namespace MailboxCrash
open Core3 (Moore)
open Mailbox (Dur Store State Cmd Event Result)

abbrev Obs := Option Mailbox.Obs

-- Unit-valued peer slots carry no state; remove them to expose the reset cut.
private def pack (s : Store) : State := (s, (), ())

private theorem pack_project (s : State) : pack s.1 = s := by
  rcases s with ⟨s, ⟨⟩, ⟨⟩⟩
  rfl

/-- Durable decisions are mutually exclusive for any occurrence. -/
def consistent (d : Dur) : Prop := ∀ id ∈ d.1, id ∉ d.2

private def consistentB (d : Dur) : Bool := d.1.all fun id => decide (id ∉ d.2)

private theorem consistentB_exact (d : Dur) : consistentB d = true ↔ consistent d := by
  simp [consistentB, consistent, List.all_eq_true]

private def baseSource (B R : Nat) (offers : List Event) : TermSource Store Cmd Mailbox.Obs State where
  step s a o t := (Mailbox.termSource B R offers).step (pack s) a o (pack t)
  permitted s a := (Mailbox.termSource B R offers).permitted (pack s) a
  terminal s d := (Mailbox.termSource B R offers).terminal (pack s) d ∧ consistent s.1

private def baseEnum (B R : Nat) (offers : List Event) : TermEnum Store Cmd Mailbox.Obs State where
  successors s a := ((Mailbox.termEnum B R offers).successors (pack s) a).map
    fun (o,t) => (o,t.1)
  permitted s a := (Mailbox.termEnum B R offers).permitted (pack s) a
  terminal s d := (Mailbox.termEnum B R offers).terminal (pack s) d && consistentB s.1

private theorem baseCorresponds (B R : Nat) (offers : List Event) :
    TermCorresponds (baseSource B R offers) (baseEnum B R offers) := by
  have rows := Mailbox.termCorresponds B R offers
  refine ⟨⟨?_, fun s a => rows.1.2 (pack s) a⟩, ?_⟩
  swap
  · intro s d
    exact Bool.and_eq_true_iff.trans (and_congr (rows.2 (pack s) d) (consistentB_exact s.1))
  intro s a o t
  change ((o,t) ∈ ((Mailbox.termEnum B R offers).successors (pack s) a).map
    (fun (o,u) => (o,u.1))) ↔ (Mailbox.termSource B R offers).step (pack s) a o (pack t)
  rw [List.mem_map, ← rows.1.1]
  constructor
  · rintro ⟨⟨o', u⟩, mem, eq⟩
    have obs : o' = o := congrArg Prod.fst eq
    have state : u.1 = t := congrArg Prod.snd eq
    rw [← state, pack_project, ← obs]
    exact mem
  · intro mem
    exact ⟨(o, pack t), mem, rfl⟩

def source (B R : Nat) (offers : List Event) : TermSource Store Cmd Obs State :=
  envCrashTermSource (baseSource B R offers) []

def enumeration (B R : Nat) (offers : List Event) : TermEnum Store Cmd Obs State :=
  envCrashTermEnum (baseEnum B R offers) []

theorem termCorresponds (B R : Nat) (offers : List Event) :
    TermCorresponds (source B R offers) (enumeration B R offers) :=
  envCrash_termCorresponds (baseCorresponds B R offers) []

-- A normal step either retains durable state or records one fresh decision.
private def delta (d e : Dur) : Prop :=
  e = d ∨ ∃ id, id ∉ d.1 ∧ id ∉ d.2 ∧
    (e = (id :: d.1, d.2) ∨ e = (d.1, id :: d.2))

private theorem withdraw_delta (s : Store) (id : Nat) : delta s.1 (Mailbox.withdraw s id).2.1 := by
  unfold Mailbox.withdraw
  split
  · rename_i h
    exact .inr ⟨id, h.2.1, h.2.2, .inr rfl⟩
  · exact .inl rfl

private theorem event_delta (B R : Nat) (s : Store) (e : Event) :
    delta s.1 (Mailbox.event B R s e).2.1 := by
  cases e with
  | defer => exact .inl rfl
  | arrive x =>
    cases x <;> simp only [Mailbox.event] <;> split <;> exact .inl rfl
  | service =>
    cases h : s.2 with
    | nil => exact .inl (by simp [Mailbox.event, h])
    | cons x q =>
      cases x with
      | cancel id => simpa [Mailbox.event, h] using withdraw_delta (s.1,q) id
      | work id =>
        simp only [Mailbox.event, h]
        split
        · exact .inl rfl
        · rename_i fresh
          exact .inr ⟨id, fun seen => fresh (.inl seen), fun gone => fresh (.inr gone), .inl rfl⟩

private theorem normal_delta {B R : Nat} {offers : List Event} {s a o t}
    (edge : (baseSource B R offers).step s a o t) : delta s.1 t.1 := by
  cases a <;> cases o
  · rename_i id _
    have eq : t = (Mailbox.withdraw s id).2 := congrArg Prod.snd edge.1.1
    rw [eq]
    exact withdraw_delta _ _
  · exact False.elim edge
  · exact False.elim edge
  · rename_i _ reply
    have eq : t = (Mailbox.event B R s reply.1).2 := congrArg Prod.snd edge.1.2.1
    rw [eq]
    exact event_delta _ _ _ _

/-- The disjoint terminal status invariant and each previously made decision
persist through arbitrary normal transitions and environment crashes. -/
theorem durable_safety {B R : Nat} {offers : List Event} {ctl : Moore (Action Cmd State) Obs M}
    {n s m t q} (path : TerminalPath (source B R offers) ctl n s m t q)
    (init : consistent s.1) : consistent t.1 ∧ s.1.1 ⊆ t.1.1 ∧ s.1.2 ⊆ t.1.2 := by
  apply envCrash_durable_invariant_terminalPath (src := baseSource B R offers)
    (I := fun d => consistent d ∧ s.1.1 ⊆ d.1 ∧ s.1.2 ⊆ d.2) [] ?_ path
      ⟨init, fun _ mem => mem, fun _ mem => mem⟩
  intro x a o y edge ⟨valid, done, gone⟩
  rcases normal_delta edge with eq | ⟨id, fresh, live, eq | eq⟩
  · rw [eq]; exact ⟨valid, done, gone⟩
  · rw [eq]
    exact ⟨fun j mem => (List.mem_cons.mp mem).elim (fun h => h.symm ▸ live) (valid j),
      fun _ mem => List.mem_cons_of_mem _ (done mem), gone⟩
  · rw [eq]
    exact ⟨fun j mem withdrawn => (List.mem_cons.mp withdrawn).elim
        (fun h => fresh (h ▸ mem)) (valid j mem), done,
      fun _ mem => List.mem_cons_of_mem _ (gone mem)⟩

private theorem processing_edge {B R : Nat} {offers : List Event} {s a t id}
    (edge : (source B R offers).step s a (some (.inr (.service, .processed id))) t) :
    id ∉ s.1.1 ∧ id ∉ s.1.2 ∧ id ∈ t.1.1 := by
  cases a with
  | inl => exact False.elim edge
  | inr u =>
    have eq : (.processed id, t) = Mailbox.event B R s .service := edge.1.2.1
    cases h : s.2 with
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
          cases eq
          exact ⟨fun h => fresh (.inl h), fun h => fresh (.inr h), List.mem_cons_self⟩

/-- After an actual processing edge, no finite intervening path (including
crashes) can enable a second processing observation for the occurrence. -/
theorem at_most_once_processing {B R : Nat} {offers : List Event}
    {ctl : Moore (Action Cmd State) Obs M} {n s a t m u q id}
    (first : (source B R offers).step s a (some (.inr (.service, .processed id))) t)
    (valid : consistent t.1) (path : TerminalPath (source B R offers) ctl n t m u q) :
    ∀ a' z, ¬ (source B R offers).step u a' (some (.inr (.service, .processed id))) z :=
  fun _ _ second => (processing_edge second).1 ((durable_safety path valid).2.1 (processing_edge first).2.2)

theorem withdrawn_never_served {B R : Nat} {offers : List Event}
    {ctl : Moore (Action Cmd State) Obs M} {n s m t q id}
    (path : TerminalPath (source B R offers) ctl n s m t q) (valid : consistent s.1)
    (withdrawn : id ∈ s.1.2) :
    ∀ a z, ¬ (source B R offers).step t a (some (.inr (.service, .processed id))) z :=
  fun _ _ edge => (processing_edge edge).2.1 ((durable_safety path valid).2.2 withdrawn)

/-- Crash is not supply, regardless of the action interrupted. -/
def supplyB (_ : Store) (_ : Cmd) : Obs → Store → Bool
  | some (.inr (.service, _)), _ => true
  | _, _ => false

theorem volatile_queue_lost_on_envCrash {B R : Nat} {offers : List Event} {s t : Store} {a : Cmd}
    {id : Nat} (pending : .work id ∈ s.2) (unprocessed : id ∉ s.1.1) (live : id ∉ s.1.2)
    (crash : (source B R offers).step s a none t) :
    t.2 = [] ∧ t.1 = s.1 ∧ s.2 ≠ t.2 ∧ .work id ∉ t.2 ∧ id ∉ t.1.1 ∧ id ∉ t.1.2 ∧
      supplyB s a none t = false := by
  change t = (s.1, []) at crash
  subst t
  exact ⟨rfl, rfl, fun eq => List.not_mem_nil (eq ▸ pending), List.not_mem_nil, unprocessed, live, rfl⟩

private def offers : List Event := [.arrive (.work 0), .arrive (.cancel 0), .defer, .service]
private def start : Store := (([], []), [])
private def initial : Bool × Store := (false, start)

-- The reply identifies the environment event; the controller can maintain
-- an exact view from its known start. Deferral lets the control peer try a
-- withdrawal; any crash erases the queue view before the next poll.
private def controller : Moore (Action Cmd State) Obs (Bool × Store) where
  move m := if m.2.1.1.isEmpty && m.2.1.2.isEmpty then
    .cont (if m.1 then .inl 0 else .inr ()) else .stop (pack m.2)
  update m
    | none => (false, (m.2.1, []))
    | some (.inl _) => (false, (Mailbox.withdraw m.2 0).2)
    | some (.inr (event, _)) => (decide (event = .defer), (Mailbox.event 2 1 m.2 event).2)

private def certificate : List (Store × (Bool × Store)) :=
  [([], []), ([0], []), ([], [0])].flatMap fun d =>
    [[], [.work 0], [.cancel 0], [.work 0, .cancel 0], [.cancel 0, .work 0]].flatMap fun queue =>
      [((d,queue), false, (d,queue)), ((d,queue), true, (d,queue))]

set_option maxRecDepth 4096 in
theorem terminal_certified :
    certifyTerminalInitial (enumeration 2 1 offers) controller certificate [start] initial = true := by decide

theorem terminal_safe (n : Nat) : TerminalSafe (source 2 1 offers) controller n start initial :=
  certifyTerminalInitial_sound (termCorresponds 2 1 offers) terminal_certified start List.mem_cons_self n

/-- Actual acceptance, crash, and then an empty environment service round.
The occurrence is neither processed nor withdrawn by the end of this prefix. -/
theorem accepted_then_lost :
    let src := source 2 1 offers
    let pending : Store := (([], []), [.work 0])
    src.step start (.inr ()) (some (.inr (.arrive (.work 0), .accepted))) pending ∧
    src.step pending (.inr ()) none start ∧
    src.step start (.inr ()) (some (.inr (.service, .empty))) start ∧
    TerminalPath src controller 3 start initial start initial := by
  dsimp only
  let pending : Store := (([], []), [.work 0])
  have admitted : (source 2 1 offers).step start (.inr ())
      (some (.inr (.arrive (.work 0), .accepted))) pending :=
    ⟨⟨List.mem_cons_self, rfl, rfl⟩, rfl⟩
  have serviced : (source 2 1 offers).step start (.inr ())
      (some (.inr (.service, .empty))) start := ⟨⟨by decide, rfl, rfl⟩, rfl⟩
  exact ⟨admitted, rfl, serviced,
    .next rfl admitted (.next (t := start) (o := none) rfl rfl
      (.next rfl serviced (.here 0 _ _)))⟩

end MailboxCrash
end SourceOracle
