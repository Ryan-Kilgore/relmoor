import SharedCompose
import Obligation

namespace SourceOracle

inductive MailItem where
  | work (id : Nat)
  | cancel (id : Nat)
  deriving DecidableEq, Repr

namespace Mailbox
open Core3 (Moore)

abbrev Dur := List Nat × List Nat
abbrev Store := Dur × List MailItem
abbrev State := Store × Unit × Unit

inductive Event where
  | arrive (item : MailItem)
  | defer
  | service
  deriving DecidableEq, Repr

inductive Result where
  | refused | deferred | accepted | empty
  | processed (id : Nat) | withdrawn (id : Nat) | tooLate (id : Nat)
  deriving DecidableEq, Repr

abbrev Cmd := Nat ⊕ Unit
abbrev Obs := Bool ⊕ (Event × Result)

/-- Removing a work item is atomic with recording its withdrawal. -/
def withdraw (s : Store) (id : Nat) : Bool × Store :=
  if .work id ∈ s.2 ∧ id ∉ s.1.1 ∧ id ∉ s.1.2 then
    (true, ((s.1.1, id :: s.1.2), s.2.erase (.work id)))
  else (false, s)

def workCount (q : List MailItem) : Nat :=
  (q.filter fun x => match x with | .work _ => true | .cancel _ => false).length

def cancelCount (q : List MailItem) : Nat :=
  (q.filter fun x => match x with | .cancel _ => true | .work _ => false).length

/-- Ordinary work is confined to B-R slots; cancel receipts may also use the
reserved slots, but no arrival may exceed total capacity B. -/
def event (B R : Nat) (s : Store) : Event → Result × Store
  | .defer => (.deferred, s)
  | .arrive (.work id) =>
    if s.2.length < B ∧ workCount s.2 < B - R ∧
        id ∉ s.1.1 ∧ id ∉ s.1.2 ∧ .work id ∉ s.2 then
      (.accepted, (s.1, s.2 ++ [.work id]))
    else (.refused, s)
  | .arrive (.cancel id) =>
    if s.2.length < B ∧ cancelCount s.2 < R then
      (.accepted, (s.1, s.2 ++ [.cancel id]))
    else (.refused, s)
  | .service => match s.2 with
    | [] => (.empty, s)
    | .work id :: q =>
      if id ∈ s.1.1 ∨ id ∈ s.1.2 then
        (.tooLate id, (s.1, q))
      else (.processed id, ((id :: s.1.1, s.1.2), q))
    | .cancel id :: q =>
      let result := withdraw (s.1, q) id
      (if result.1 then .withdrawn id else .tooLate id, result.2)

def controllerSource : Source (Store × Unit) Nat Bool where
  step s a o t := (o, t.1) = withdraw s.1 a ∧ t.2 = s.2
  permitted _ _ := True

def controllerEnum : Enumeration (Store × Unit) Nat Bool where
  successors s a := let r := withdraw s.1 a; [(r.1, (r.2, s.2))]
  permitted _ _ := true

def envSource (B R : Nat) (offers : List Event) : Source (Store × Unit) Unit (Event × Result) where
  step s _ o t := o.1 ∈ offers ∧ (o.2, t.1) = event B R s.1 o.1 ∧ t.2 = s.2
  permitted _ _ := True

def envEnum (B R : Nat) (offers : List Event) : Enumeration (Store × Unit) Unit (Event × Result) where
  successors s _ := offers.map fun e => let r := event B R s.1 e; ((e, r.1), (r.2, s.2))
  permitted _ _ := true

theorem controllerCorresponds : Corresponds controllerSource controllerEnum := by
  constructor
  · rintro ⟨g,l⟩ a o ⟨g',l'⟩
    simp [controllerSource, controllerEnum, Prod.ext_iff, and_assoc, and_comm]
  · intro s a
    simp [controllerSource, controllerEnum]

theorem envCorresponds (B R : Nat) (offers : List Event) :
    Corresponds (envSource B R offers) (envEnum B R offers) := by
  constructor
  · rintro ⟨g,l⟩ a ⟨e,b⟩ ⟨g',l'⟩
    simp only [envSource, envEnum, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨x, hx, ⟨rfl, hb⟩, hg⟩
      exact ⟨hx, Prod.ext hb.symm hg.1.symm, trivial⟩
    · rintro ⟨he, h, _⟩
      have hb := congrArg Prod.fst h
      have hg := congrArg Prod.snd h
      exact ⟨e, he, ⟨rfl, hb.symm⟩, hg.symm, trivial⟩
  · intro s a
    simp [envSource, envEnum]

def source (B R : Nat) (offers : List Event) : Source State Cmd Obs :=
  sharedComposeSource controllerSource (envSource B R offers)

def enumeration (B R : Nat) (offers : List Event) : Enumeration State Cmd Obs :=
  sharedComposeEnum controllerEnum (envEnum B R offers)

theorem corresponds (B R : Nat) (offers : List Event) :
    Corresponds (source B R offers) (enumeration B R offers) :=
  sharedCompose_corresponds controllerCorresponds (envCorresponds B R offers)

def termSource (B R : Nat) (offers : List Event) : TermSource State Cmd Obs State :=
  sharedComposeTermSource controllerSource (envSource B R offers) (fun s report => s = report)

def termEnum (B R : Nat) (offers : List Event) : TermEnum State Cmd Obs State :=
  sharedComposeTermEnum controllerEnum (envEnum B R offers) (fun s report => decide (s = report))

theorem termCorresponds (B R : Nat) (offers : List Event) :
    TermCorresponds (termSource B R offers) (termEnum B R offers) :=
  sharedCompose_termCorresponds controllerCorresponds (envCorresponds B R offers)
    (fun _ _ => decide_eq_true_iff)

/-- One-based position of the first occurrence; zero means absent. -/
def occRank (id : Nat) : List MailItem → Nat
  | [] => 0
  | x :: xs => if x = .work id then 1 else if occRank id xs = 0 then 0 else occRank id xs + 1

theorem occRank_pos_iff (id : Nat) (q : List MailItem) : 0 < occRank id q ↔ .work id ∈ q := by
  induction q with
  | nil => simp [occRank]
  | cons x xs ih =>
    simp only [occRank, List.mem_cons]
    by_cases h : x = .work id
    · simp [h]
    · simp only [h, Ne.symm h, ite_false, false_or]
      split
      · simp_all
      · rename_i nz
        exact ⟨fun _ => ih.mp (Nat.pos_of_ne_zero nz), fun _ => Nat.zero_lt_succ _⟩

theorem occRank_le_length (id : Nat) (q : List MailItem) : occRank id q ≤ q.length := by
  induction q with
  | nil => simp [occRank]
  | cons x xs ih =>
    simp only [occRank, List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ ih

theorem occRank_le_capacity (id : Nat) (q : List MailItem) (B : Nat)
    (capacity : q.length ≤ B) : occRank id q ≤ B :=
  Nat.le_trans (occRank_le_length id q) capacity

theorem occRank_append_of_mem (id : Nat) (q r : List MailItem)
    (present : .work id ∈ q) : occRank id (q ++ r) = occRank id q := by
  induction q with
  | nil => simp at present
  | cons x xs ih =>
    simp only [List.mem_cons] at present
    simp only [List.cons_append, occRank]
    by_cases h : x = .work id
    · simp [h]
    · have mem : .work id ∈ xs := present.resolve_left (Ne.symm h)
      simp only [h, ite_false, ih mem]

theorem occRank_dequeue (id : Nat) (x : MailItem) (q : List MailItem)
    (other : x ≠ .work id) (present : .work id ∈ q) :
    occRank id (x :: q) = occRank id q + 1 := by
  have hp := (occRank_pos_iff id q).mpr present
  simp [occRank, other, Nat.ne_of_gt hp]

theorem occRank_dequeue_lt (id : Nat) (x : MailItem) (q : List MailItem)
    (other : x ≠ .work id) (present : .work id ∈ q) :
    occRank id q < occRank id (x :: q) := by
  rw [occRank_dequeue id x q other present]
  exact Nat.lt_succ_self _

theorem service_work_rank_drop (B R id head : Nat) (d : Dur) (q : List MailItem)
    (other : head ≠ id) (present : .work id ∈ q)
    (fresh₁ : head ∉ d.1) (fresh₂ : head ∉ d.2) :
    event B R (d, .work head :: q) .service =
        (.processed head, ((head :: d.1, d.2), q)) ∧
      occRank id q < occRank id (.work head :: q) := by
  refine ⟨?_, occRank_dequeue_lt id (.work head) q ?_ present⟩
  · simp [event, fresh₁, fresh₂]
  · intro h
    exact other (MailItem.work.inj h)

theorem cancel_admitted (B R id : Nat) (s : Store)
    (total : s.2.length < B) (reserved : cancelCount s.2 < R) :
    event B R s (.arrive (.cancel id)) = (.accepted, (s.1, s.2 ++ [.cancel id])) := by
  simp [event, total, reserved]

theorem cancel_refused (B R id : Nat) (s : Store)
    (full : R ≤ cancelCount s.2) :
    event B R s (.arrive (.cancel id)) = (.refused, s) := by
  simp [event, Nat.not_lt_of_ge full]

private theorem class_counts (q : List MailItem) : workCount q + cancelCount q = q.length := by
  induction q with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · change (workCount xs + 1) + cancelCount xs = xs.length + 1
      rw [Nat.succ_add, ih]
    · change workCount xs + (cancelCount xs + 1) = xs.length + 1
      rw [Nat.add_succ, ih]

/-- Even at full ordinary occupancy, an unused reserved slot is available. -/
theorem reserved_cancel_admitted (B R id : Nat) (s : Store) (le : R ≤ B)
    (ordinary : workCount s.2 ≤ B - R) (reserved : cancelCount s.2 < R) :
    event B R s (.arrive (.cancel id)) = (.accepted, (s.1, s.2 ++ [.cancel id])) := by
  apply cancel_admitted B R id s _ reserved
  rw [← class_counts]
  exact (Nat.lt_of_le_of_lt (Nat.add_le_add_right ordinary _)
    (Nat.add_lt_add_left reserved _)).trans_eq (Nat.sub_add_cancel le)

namespace Example

def start : State := ((([], []), [.work 0]), (), ())
def done : State := ((([0], []), []), (), ())
def poll : Moore (Action Cmd State) Obs Unit where
  move _ := .cont (.inr ())
  update _ _ := ()

def workFirst : State := ((([], []), [.work 0, .cancel 0]), (), ())
def afterWork : State := ((([0], []), [.cancel 0]), (), ())
def afterLate : State := ((([0], []), []), (), ())
def empty : State := ((([], []), []), (), ())
def withdrawn : State := ((([], [0]), []), (), ())
def bothOffers : List Event := [.arrive (.work 0), .arrive (.cancel 0), .service]

def withdrawCtl : Moore (Action Cmd State) Obs Nat where
  move n := if n = 1 then .cont (.inl 0) else .cont (.inr ())
  update n _ := n + 1

theorem inplace_beats_queued_cancel :
    TerminalPath (termSource 2 1 bothOffers) withdrawCtl 3 empty 0 withdrawn 3 ∧
    TerminalPath (termSource 2 1 bothOffers) poll 4 empty () afterLate () := by
  constructor
  · refine .next (t := start) (o := .inr (.arrive (.work 0), .accepted)) rfl ?_
      (.next (t := withdrawn) (o := .inl true) rfl ?_
        (.next (t := withdrawn) (o := .inr (.service, .empty)) rfl ?_ (.here 0 _ _)))
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, envSource]
      decide
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, controllerSource]
      decide
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, envSource]
      decide
  · refine .next (t := start) (o := .inr (.arrive (.work 0), .accepted)) rfl ?_
      (.next (t := workFirst) (o := .inr (.arrive (.cancel 0), .accepted)) rfl ?_
        (.next (t := afterWork) (o := .inr (.service, .processed 0)) rfl ?_
          (.next (t := afterLate) (o := .inr (.service, .tooLate 0)) rfl ?_ (.here 0 _ _))))
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, envSource]
      decide
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, envSource]
      decide
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, envSource]
      decide
    · dsimp [termSource, sharedComposeTermSource, sharedComposeSource, envSource]
      decide

/-- The counterfactual scheduler changes only environment service: it stably
partitions receipts ahead of work before calling the same service operation. -/
def priorityQueue (q : List MailItem) : List MailItem :=
  q.filter (fun x => match x with | .cancel _ => true | _ => false) ++
  q.filter (fun x => match x with | .work _ => true | _ => false)

def priorityEvent (B R : Nat) (s : Store) (e : Event) : Result × Store :=
  match e with
  | .service => event B R (s.1, priorityQueue s.2) .service
  | _ => event B R s e

def priorityEnv (B R : Nat) (es : List Event) : Source (Store × Unit) Unit (Event × Result) where
  step s _ o t := o.1 ∈ es ∧ (o.2, t.1) = priorityEvent B R s.1 o.1 ∧ t.2 = s.2
  permitted _ _ := True

def prioritySource (B R : Nat) (es : List Event) : TermSource State Cmd Obs State :=
  sharedComposeTermSource controllerSource (priorityEnv B R es) (fun s report => s = report)

def starvationOffers : List Event :=
  [.arrive (.work 0), .arrive (.cancel 1), .service]
def starvationMiddle : State := ((([], []), [.work 0, .cancel 1]), (), ())
def pending (s : State) : Prop := .work 0 ∈ s.1.2
def serviceSupply (_ : State) (_ : Cmd) (o : Obs) (_ : State) : Prop :=
  ∃ r, o = .inr (.service, r)

theorem priority_admits_work :
    TerminalPath (prioritySource 2 1 starvationOffers) poll 1 empty () start () := by
  refine .next (t := start) (o := .inr (.arrive (.work 0), .accepted)) rfl ?_ (.here 0 _ _)
  dsimp [prioritySource, sharedComposeTermSource, sharedComposeSource, priorityEnv]
  decide

/-- For every k, k actual service edges are consumed while the very same
accepted work remains pending at every intermediate cut. -/
theorem cancel_first_starves_ordinary (k : Nat) :
    SupplyPath (prioritySource 2 1 starvationOffers) poll serviceSupply pending
      k start () start () := by
  induction k with
  | zero => exact .here (by dsimp [pending, start]; decide)
  | succ k ih =>
    refine .unsupplied (t := starvationMiddle)
      (o := .inr (.arrive (.cancel 1), .accepted)) (by dsimp [pending, start]; decide)
      rfl ?_ ?_ (.supplied (t := start) (o := .inr (.service, .tooLate 1))
        (by dsimp [pending, starvationMiddle]; decide) rfl ?_ ?_ ih)
    · dsimp [prioritySource, sharedComposeTermSource, sharedComposeSource, priorityEnv]
      decide
    · rintro ⟨r, h⟩
      cases h
    · dsimp [prioritySource, sharedComposeTermSource, sharedComposeSource, priorityEnv]
      decide
    · exact ⟨.tooLate 1, rfl⟩

end Example

namespace ArrivalExample
open Example (start done workFirst afterWork)

def offers : List Event :=
  [.defer, .service, .arrive (.work 0), .arrive (.cancel 0)]

inductive Phase where | alone | receipt | doneAlone | doneReceipt
  deriving DecidableEq

def ctl : Moore (Action Cmd State) Obs Phase where
  move
    | .alone | .receipt => .cont (.inr ())
    | .doneAlone => .stop done
    | .doneReceipt => .stop afterWork
  update p o := match p, o with
    | .alone, .inr (.arrive (.cancel 0), .accepted) => .receipt
    | .alone, .inr (.service, .processed 0) => .doneAlone
    | .receipt, .inr (.service, .processed 0) => .doneReceipt
    | _, _ => p

def cert : List (State × Phase) :=
  [(start, .alone), (workFirst, .receipt), (done, .doneAlone), (afterWork, .doneReceipt)]
def measure (p : State × Phase) := occRank 0 p.1.1.2
def discharged (s : State) : Bool := decide (0 ∈ s.1.1.1)
def supplyB (_ : State) (_ : Cmd) (o : Obs) (_ : State) : Bool :=
  match o with | .inr (.service, _) => true | _ => false

theorem terminal_certified :
    certifyTerminalInitial (termEnum 2 1 offers) ctl cert [start] .alone = true := by decide

theorem obligation_certified :
    certifyObligationInitial (termEnum 2 1 offers) ctl cert measure discharged supplyB
      [start] .alone = true := by decide

theorem terminal_sound (n : Nat) :
    TerminalSafe (termSource 2 1 offers) ctl n start .alone :=
  certifyTerminalInitial_sound (termCorresponds 2 1 offers) terminal_certified
    start List.mem_cons_self n

theorem obligation_sound :
    (∀ k z q, measure (start, .alone) ≤ k →
      ¬ SupplyPath (termSource 2 1 offers) ctl
        (fun s a o t => supplyB s a o t = true)
        (fun s => ¬ discharged s = true) k start .alone z q) ∧
    (∀ n t q d, TerminalPath (termSource 2 1 offers) ctl n start .alone t q →
      ctl.move q = .stop d →
      ∃ l r u p, l + r = n ∧
        TerminalPath (termSource 2 1 offers) ctl l start .alone u p ∧
        discharged u = true ∧
        TerminalPath (termSource 2 1 offers) ctl r u p t q) :=
  certifyObligationInitial_sound (termCorresponds 2 1 offers)
    (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) obligation_certified
    start List.mem_cons_self

end ArrivalExample

private theorem mem_erase_other (id : Nat) (item : MailItem) (q : List MailItem)
    (different : item ≠ .work id) (present : .work id ∈ q) :
    .work id ∈ q.erase item := by
  induction q with
  | nil => simp at present
  | cons x xs ih =>
    by_cases hx : x = item
    · subst x
      have tail : .work id ∈ xs := by
        simpa [List.mem_cons, different, Ne.symm different] using present
      simpa using tail
    · have eraseHead : (x :: xs).erase item = x :: xs.erase item := by
        apply List.erase_cons_tail
        simpa using hx
      rw [eraseHead]
      rcases List.mem_cons.mp present with head | tail
      · exact List.mem_cons.mpr (Or.inl head)
      · exact List.mem_cons.mpr (Or.inr (ih tail))

/-- Removing a different queued item cannot push an existing work item back. -/
theorem occRank_erase_other (id : Nat) (item : MailItem) (q : List MailItem)
    (different : item ≠ .work id) (present : .work id ∈ q) :
    occRank id (q.erase item) ≤ occRank id q := by
  induction q with
  | nil => simp at present
  | cons x xs ih =>
    by_cases hx : x = item
    · subst x
      have tail : .work id ∈ xs := by
        simpa [List.mem_cons, different, Ne.symm different] using present
      simpa using Nat.le_of_lt (occRank_dequeue_lt id item xs different tail)
    · have eraseHead : (x :: xs).erase item = x :: xs.erase item := by
        apply List.erase_cons_tail
        simpa using hx
      rw [eraseHead]
      by_cases target : x = .work id
      · simp [occRank, target]
      · have tail : .work id ∈ xs := by
          simpa [List.mem_cons, target, Ne.symm target] using present
        have remaining : .work id ∈ xs.erase item :=
          mem_erase_other id item xs different tail
        rw [occRank_dequeue id x (xs.erase item) target remaining,
          occRank_dequeue id x xs target tail]
        exact Nat.succ_le_succ (ih tail)

/-- Unrelated successful targeted withdrawal never increases the work rank. -/
theorem withdraw_other_rank (s : Store) (target other : Nat)
    (different : other ≠ target) (present : .work target ∈ s.2) :
    occRank target (withdraw s other).2.2 ≤ occRank target s.2 := by
  unfold withdraw
  split
  · exact occRank_erase_other target (.work other) s.2
      (by intro h; exact different (MailItem.work.inj h)) present
  · exact Nat.le_refl _

/-- Even when the head receipt withdraws another queued work item, servicing
it strictly advances an unrelated pending work item. -/
theorem service_cancel_rank_drop (B R target other : Nat) (d : Dur) (q : List MailItem)
    (different : other ≠ target) (present : .work target ∈ q) :
    occRank target (event B R (d, .cancel other :: q) .service).2.2 <
      occRank target (.cancel other :: q) := by
  change occRank target (withdraw (d, q) other).2.2 <
    occRank target (.cancel other :: q)
  exact Nat.lt_of_le_of_lt (withdraw_other_rank (d, q) target other different present)
    (occRank_dequeue_lt target (.cancel other) q (by simp) present)

/-- Deferral and either kind of arrival do not disturb an already queued
item: accepted arrivals append and refused arrivals leave the store alone. -/
theorem nonservice_rank (B R target : Nat) (s : Store) (e : Event)
    (notService : e ≠ .service) (present : .work target ∈ s.2) :
    occRank target (event B R s e).2.2 = occRank target s.2 := by
  cases e with
  | defer => rfl
  | service => exact False.elim (notService rfl)
  | arrive item =>
    cases item with
    | work id =>
      simp only [event]
      split <;> simp_all [occRank_append_of_mem]
    | cancel id =>
      simp only [event]
      split <;> simp_all [occRank_append_of_mem]

theorem withdraw_capacity (s : Store) (id B : Nat) (bound : s.2.length ≤ B) :
    (withdraw s id).2.2.length ≤ B := by
  unfold withdraw
  split
  · exact Nat.le_trans List.length_erase_le bound
  · exact bound

theorem event_capacity (B R : Nat) (s : Store) (e : Event)
    (bound : s.2.length ≤ B) : (event B R s e).2.2.length ≤ B := by
  rcases s with ⟨d, q⟩
  cases e with
  | defer => exact bound
  | arrive item =>
    cases item with
    | work id =>
      simp only [event]
      split
      · rename_i h
        simpa using Nat.succ_le_of_lt h.1
      · exact bound
    | cancel id =>
      simp only [event]
      split
      · rename_i h
        simpa using Nat.succ_le_of_lt h.1
      · exact bound
  | service =>
    cases q with
    | nil => exact bound
    | cons x q =>
      have tail : q.length ≤ B := Nat.le_trans (Nat.le_succ _) bound
      cases x with
      | work id =>
        simp only [event]
        split <;> exact tail
      | cancel id =>
        simpa [event] using withdraw_capacity (d, q) id B tail

theorem step_capacity (B R : Nat) (es : List Event) {s t : State} {a : Cmd} {o : Obs}
    (bound : s.1.2.length ≤ B) (edge : (source B R es).step s a o t) :
    t.1.2.length ≤ B := by
  rcases s with ⟨g, l, r⟩
  rcases t with ⟨g', l', r'⟩
  cases a with
  | inl id =>
    cases o with
    | inl b =>
      have eq : g' = (withdraw g id).2 := congrArg Prod.snd edge.1.1
      simpa [eq] using withdraw_capacity g id B bound
    | inr o => exact False.elim edge
  | inr u =>
    cases o with
    | inl b => exact False.elim edge
    | inr o =>
      have eq : g' = (event B R g o.1).2 := congrArg Prod.snd edge.1.2.1
      simpa [eq] using event_capacity B R g o.1 bound

theorem path_rank_le_capacity (B R : Nat) (es : List Event) (id : Nat)
    {ctl : Moore (Action Cmd State) Obs M} {n s m t q}
    (path : TerminalPath (termSource B R es) ctl n s m t q)
    (bound : s.1.2.length ≤ B) : occRank id t.1.2 ≤ B := by
  have bounded : t.1.2.length ≤ B := by
    induction path with
    | here => exact bound
    | next move edge tail ih => exact ih (step_capacity B R es bound edge)
  exact occRank_le_capacity id t.1.2 B bounded

def pendingStore (id : Nat) (s : Store) : Prop :=
  .work id ∈ s.2 ∧ id ∉ s.1.1 ∧ id ∉ s.1.2

def pending (id : Nat) (s : State) : Prop := pendingStore id s.1

def suppliedService (_ : State) (_ : Cmd) (o : Obs) (_ : State) : Prop :=
  ∃ r, o = .inr (.service, r)

theorem withdraw_pending_rank (s : Store) (id other : Nat)
    (before : pendingStore id s) (after : pendingStore id (withdraw s other).2) :
    occRank id (withdraw s other).2.2 ≤ occRank id s.2 := by
  by_cases same : other = id
  · subst other
    simp [pendingStore, withdraw, before.1, before.2.1, before.2.2] at after
  · exact withdraw_other_rank s id other same before.1

theorem service_pending_rank (B R id : Nat) (s : Store)
    (before : pendingStore id s) (after : pendingStore id (event B R s .service).2) :
    occRank id (event B R s .service).2.2 < occRank id s.2 := by
  rcases s with ⟨⟨processed, withdrawn⟩, queue⟩
  cases queue with
  | nil => simp [pendingStore] at before
  | cons x q =>
    cases x with
    | work head =>
      by_cases same : head = id
      · subst head
        simp [pendingStore, event, before.2.1, before.2.2] at after
      · have inTail : .work id ∈ q := by
          simpa [pendingStore, List.mem_cons, same, Ne.symm same] using before.1
        have drop := occRank_dequeue_lt id (.work head) q
          (by intro h; exact same (MailItem.work.inj h)) inTail
        simp only [event]
        split <;> exact drop
    | cancel other =>
      have inTail : .work id ∈ q := by
        simpa [pendingStore, List.mem_cons] using before.1
      by_cases same : other = id
      · subst other
        simp [pendingStore, event, withdraw, inTail, before.2.1, before.2.2] at after
      · exact service_cancel_rank_drop B R id other (processed, withdrawn) q same inTail

theorem supplied_edge_rank (B R id : Nat) (es : List Event)
    {s t : State} {a : Cmd} {o : Obs}
    (before : pending id s) (after : pending id t)
    (edge : (termSource B R es).step s a o t)
    (supplied : suppliedService s a o t) :
    occRank id t.1.2 < occRank id s.1.2 := by
  rcases supplied with ⟨reply, rfl⟩
  rcases s with ⟨g, l, r⟩
  rcases t with ⟨g', l', r'⟩
  cases a with
  | inl other => exact False.elim edge
  | inr u =>
    have eq : g' = (event B R g .service).2 := congrArg Prod.snd edge.1.2.1
    subst g'
    exact service_pending_rank B R id g before after

theorem edge_rank_nonincreasing (B R id : Nat) (es : List Event)
    {s t : State} {a : Cmd} {o : Obs}
    (before : pending id s) (after : pending id t)
    (edge : (termSource B R es).step s a o t) :
    occRank id t.1.2 ≤ occRank id s.1.2 := by
  rcases s with ⟨g, l, r⟩
  rcases t with ⟨g', l', r'⟩
  cases a with
  | inl other =>
    cases o with
    | inl reply =>
      have eq : g' = (withdraw g other).2 := congrArg Prod.snd edge.1.1
      subst g'
      exact withdraw_pending_rank g id other before after
    | inr o => exact False.elim edge
  | inr u =>
    cases o with
    | inl reply => exact False.elim edge
    | inr o =>
      have eq : g' = (event B R g o.1).2 := congrArg Prod.snd edge.1.2.1
      subst g'
      change pendingStore id (event B R g o.1).2 at after
      by_cases service : o.1 = .service
      · simpa [service] using Nat.le_of_lt (service_pending_rank B R id g before
          (by simpa [service] using after))
      · exact Nat.le_of_eq (nonservice_rank B R id g o.1 service before.1)

/-- Every supplied service strictly consumes rank while the target remains
pending; arbitrary other edges cannot increase it. -/
theorem pending_supply_rank (B R id : Nat) (es : List Event)
    {ctl : Moore (Action Cmd State) Obs M} {k s m t q}
    (path : SupplyPath (termSource B R es) ctl suppliedService (pending id) k s m t q) :
    k < occRank id s.1.2 := by
  have start_pending {k : Nat} {s t : State} {m q : M}
      (p : SupplyPath (termSource B R es) ctl suppliedService (pending id) k s m t q) :
      pending id s := by cases p <;> assumption
  induction path with
  | here hp => exact (occRank_pos_iff id _).mpr hp.1
  | supplied hp move edge service tail ih =>
    have after := start_pending tail
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih)
      (supplied_edge_rank B R id es hp after edge service)
  | unsupplied hp move edge notService tail ih =>
    have after := start_pending tail
    exact Nat.lt_of_lt_of_le ih (edge_rank_nonincreasing B R id es hp after edge)

theorem no_pending_after_B_services (B R id : Nat) (es : List Event)
    {ctl : Moore (Action Cmd State) Obs M} {k s m t q}
    (capacity : s.1.2.length ≤ B) (enough : B ≤ k) :
    ¬ SupplyPath (termSource B R es) ctl suppliedService (pending id) k s m t q := by
  intro path
  have strict := pending_supply_rank B R id es path
  have upper := occRank_le_capacity id s.1.2 B capacity
  exact Nat.not_lt_of_ge (Nat.le_trans upper enough) strict

end Mailbox
end SourceOracle
