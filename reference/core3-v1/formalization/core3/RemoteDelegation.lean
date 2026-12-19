import ProjectedController
import CrashBoundary
import Obligation

namespace SourceOracle.RemoteDelegation
open Core3 (Moore)

structure Local where
  active : Option Nat := none
  revoked : Bool := false
  recorded : Option Nat := none
  deriving DecidableEq

structure Recipient where
  revoked : Bool := false
  joined : Bool := false
  committedKeys : List Nat := []
  dup : Bool := false
  orphan : Bool := false
  deriving DecidableEq

inductive Vol where
  | idle | pending (key : Nat) | receipt (key : Nat)
  deriving DecidableEq

inductive LocalCmd where | dispatch (key : Nat) | revoke | localReceipt
inductive LocalReply where | sent | revoked | received | rejected
inductive Report where | committed | notCommitted
  deriving DecidableEq
inductive RecipientReply where | waiting | fenced | completed | joined (report : Report)

abbrev Durable := Local × Recipient
abbrev State := Durable × Vol
abbrev Cmd := LocalCmd ⊕ Unit
abbrev Reply := LocalReply ⊕ RecipientReply
abbrev Obs := Option Reply
abbrev Routed := Option LocalReply ⊕ RecipientReply

def start : State := (({}, {}), .idle)

private def localRow (s : State) : LocalCmd → LocalReply × State
  | .dispatch k => match s.2 with
    | .idle =>
      if s.1.1.revoked then (.rejected, s)
      else (.sent, (({ s.1.1 with active := some k }, s.1.2), .pending k))
    | _ => (.rejected, s)
  | .revoke => (.revoked, (({ s.1.1 with revoked := true }, s.1.2), s.2))
  | .localReceipt => match s.2 with
    | .receipt k =>
      if s.1.1.revoked = true ∨ s.1.1.active ≠ some k then (.rejected, (s.1, .idle))
      else (.received, (({ s.1.1 with recorded := some k }, s.1.2), .idle))
    | _ => (.rejected, s)

/-- The effect guard cannot consult local authority. `none` rejects the
request; a deduplicated retry may acknowledge without applying the effect. -/
def remoteCommit (fenced idemp : Bool) (r : Recipient) (k : Nat) : Option Recipient :=
  if fenced && r.revoked then none else
  let seen := decide (k ∈ r.committedKeys)
  if idemp && seen then some r else
    some { r with committedKeys := k :: r.committedKeys, dup := r.dup || seen,
                  orphan := r.orphan || r.revoked }

private def reportFor (k : Nat) (r : Recipient) : Report :=
  if k ∈ r.committedKeys then .committed else .notCommitted

private def advance (fenced idemp : Bool) (key : Nat) (s : State) : RecipientReply × State :=
  match s.2 with
  | .pending k => match remoteCommit fenced idemp s.1.2 k with
    | none => (.completed, (s.1, .idle))
    | some r => (.completed, ((s.1.1, r), .receipt k))
  | _ => (.joined (reportFor key s.1.2),
      ((s.1.1, { s.1.2 with revoked := true, joined := true }), s.2))

-- Polling grants the environment a choice: defer, install the recipient
-- fence without consuming the wire, or advance the work/settlement protocol.
private def recipientRows (fenced idemp : Bool) (key : Nat) (s : State) : List (RecipientReply × State) :=
  [(.waiting, s), (.fenced, ((s.1.1, { s.1.2 with revoked := true }), s.2)), advance fenced idemp key s]

-- The only shared coordinate is the protocol state. The empty private slots
-- of SharedCompose are framed and erased, exposing the Dur × Vol crash cut.
private def peer (rows : State → A → List (O × State)) : Source (State × Unit) A O where
  step s a o t := (o,t.1) ∈ rows s.1 a
  permitted _ _ := True
private def peerEnum (rows : State → A → List (O × State)) : Enumeration (State × Unit) A O where
  successors s a := (rows s.1 a).map fun (o,t) => (o,t,())
  permitted _ _ := true
private theorem peer_rows (rows : State → A → List (O × State)) : Corresponds (peer rows) (peerEnum rows) := by
  constructor
  · rintro ⟨s, ⟨⟩⟩ a o ⟨t, ⟨⟩⟩
    simp [peer, peerEnum, List.mem_map]
  · exact fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩

private def localRows (s : State) (a : LocalCmd) := [localRow s a]
private def receiveRows (f i : Bool) (k : Nat) (s : State) (_ : Unit) := recipientRows f i k s
private def pack (s : State) : State × Unit × Unit := (s, (), ())

def discharged (s : State) : Bool := s.1.2.joined
private def truthful (k : Nat) (s : State) (d : Report) : Prop :=
  discharged s = true ∧ s.1.2.revoked = true ∧ reportFor k s.1.2 = d

private def base (f i : Bool) (k : Nat) : TermSource State Cmd Reply Report where
  step s a o t := (sharedComposeSource (peer localRows) (peer (receiveRows f i k))).step (pack s) a o (pack t)
  permitted s a := (sharedComposeSource (peer localRows) (peer (receiveRows f i k))).permitted (pack s) a
  terminal := truthful k

private def table (f i : Bool) (k : Nat) : TermEnum State Cmd Reply Report where
  successors s a := ((sharedComposeEnum (peerEnum localRows) (peerEnum (receiveRows f i k))).successors
    (pack s) a).map fun (o,t) => (o,t.1)
  permitted s a := (sharedComposeEnum (peerEnum localRows) (peerEnum (receiveRows f i k))).permitted (pack s) a
  terminal s d := (discharged s && s.1.2.revoked) && decide (reportFor k s.1.2 = d)

def source (fenced idemp : Bool) (key : Nat) := envCrashTermSource (base fenced idemp key) Vol.idle
def enumeration (fenced idemp : Bool) (key : Nat) := envCrashTermEnum (table fenced idemp key) Vol.idle

theorem termCorresponds (f i : Bool) (k : Nat) : TermCorresponds (source f i k) (enumeration f i k) := by
  apply envCrash_termCorresponds
  have rows := sharedCompose_corresponds (peer_rows localRows) (peer_rows (receiveRows f i k))
  refine ⟨⟨?_, fun s a => rows.2 (pack s) a⟩, ?_⟩
  · intro s a o t
    change ((o,t) ∈ ((sharedComposeEnum (peerEnum localRows) (peerEnum (receiveRows f i k))).successors
      (pack s) a).map (fun (o,u) => (o,u.1))) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨o', u, ⟨⟩, ⟨⟩⟩, mem, eq⟩
      cases eq
      exact (rows.1 ..).mp mem
    · intro edge
      exact ⟨(o,pack t), (rows.1 ..).mpr edge, rfl⟩
  · intro s d
    simp [table, base, truthful, Bool.and_eq_true, and_assoc]

private abbrev clean (r : Recipient) : Prop :=
  r.orphan = false ∧ r.dup = false ∧ r.committedKeys.Nodup

/-- A fenced recipient never changes its effects, including when a new
request has been dispatched by a local store that has not yet revoked. -/
theorem fenced_rejects (r : Recipient) (k : Nat) (revoked : r.revoked = true) (i : Bool) :
    remoteCommit true i r k = none := by simp [remoteCommit, revoked]

private theorem commit_clean {r r' : Recipient} {k : Nat} (h : clean r)
    (commit : remoteCommit true true r k = some r') : clean r' := by
  unfold remoteCommit at commit
  cases hr : r.revoked with
  | true => simp [hr] at commit
  | false =>
    by_cases seen : k ∈ r.committedKeys
    · simp only [hr, Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and,
        decide_eq_true seen, ite_true, Option.some.injEq] at commit
      rw [← commit]
      exact h
    · have hs : decide (k ∈ r.committedKeys) = false := decide_eq_false seen
      simp only [hr, hs, Bool.and_false, Bool.false_eq_true, ite_false, Bool.or_false,
        Option.some.injEq] at commit
      rw [← commit]
      exact ⟨h.1, h.2.1, List.nodup_cons.mpr ⟨seen, h.2.2⟩⟩

private theorem advance_clean (key : Nat) (s : State) (h : clean s.1.2) :
    clean (advance true true key s).2.1.2 := by
  cases hv : s.2 with
  | idle | receipt => simpa only [advance, hv] using h
  | pending k =>
    cases hc : remoteCommit true true s.1.2 k with
    | none => simpa only [advance, hv, hc] using h
    | some r => simpa only [advance, hv, hc] using commit_clean h hc

/-- The policy and length are arbitrary, and dispatch can use any natural
key on any visit. The effect list, not just the sticky monitors, is checked. -/
theorem remote_at_most_once_all_keys (query : Nat) {ctl : Moore (Action Cmd Report) Obs M}
    {n m t q} (path : TerminalPath (source true true query) ctl n start m t q) :
    t.1.2.orphan = false ∧ t.1.2.dup = false ∧ ∀ k : Nat, t.1.2.committedKeys.count k ≤ 1 := by
  have h := envCrash_durable_invariant_terminalPath (src := base true true query)
    (I := fun d => clean d.2) Vol.idle (by
      intro s a o t edge hs
      cases a <;> cases o
      · have eq : (_, t) = localRow s _ := List.mem_singleton.mp edge.1
        rw [congrArg (fun p : LocalReply × State => p.2.1.2) eq]
        rename_i a o
        cases a <;> cases hv : s.2 <;> simp only [localRow, hv] <;>
          first | exact hs | split <;> exact hs
      · exact False.elim edge
      · exact False.elim edge
      · have mem : (_, t) ∈ recipientRows true true query s := edge.1
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq; exact hs
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq; exact hs
        have eq := List.mem_singleton.mp mem
        rw [congrArg (fun p : RecipientReply × State => p.2.1.2) eq]
        exact advance_clean query s hs) path ⟨rfl, rfl, .nil⟩
  exact ⟨h.1, h.2.1, List.nodup_iff_count.mp h.2.2⟩

inductive Public where | localReply (o : LocalReply) | quiet | joined (d : Report)

def pubRecipient (quiescentAck : Bool) : Routed → Public
  | .inl (some o) => .localReply o
  | .inr (.joined d) => if quiescentAck then .joined d else .quiet
  | _ => .quiet

def pubLocal := pubRecipient false

private def route : Obs → Routed
  | none => .inl none
  | some (.inl o) => .inl (some o)
  | some (.inr o) => .inr o

private def projected (pub : Routed → Public) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms) :=
  (publicProjectedTermController pub l r sched).map id (fun _ o => route o)

private def localFor (k : Nat) : Local := { active := some k }
private def sent (k : Nat) : State := ((localFor k, {}), .pending k)
private def applied (k : Nat) : State := ((localFor k, { committedKeys := [k] }), .receipt k)
private def lost (k : Nat) : State := ((applied k).1, .idle)
private def joined (k : Nat) (keys : List Nat) (wire : Vol := .idle) : State :=
  ((localFor k, { revoked := true, joined := true, committedKeys := keys }), wire)

-- A fixed command word witnesses reachability; the environment still chooses
-- the transitions, including whether a command returns a crash observation.
private def witness : Moore (Action Cmd Report) Obs (List Cmd) :=
  ⟨fun m => .cont (m.headD (.inr ())), fun m _ => m.drop 1⟩

theorem no_fence_allows_orphan :
    ∃ t, TerminalPath (source false true 0) witness 5 start
      [.inl (.dispatch 0), .inl .revoke, .inr (), .inr (), .inl .localReceipt] t [] ∧
      t.1.2.orphan = true ∧ t.1.1.recorded = none ∧ t.2 = .idle := by
  let revoked : State := (({ active := some 0, revoked := true }, {}), .pending 0)
  let fenced : State := ((revoked.1.1, { revoked := true }), .pending 0)
  let late : State := ((revoked.1.1, { revoked := true, committedKeys := [0], orphan := true }), .receipt 0)
  refine ⟨(late.1,.idle), ?_, rfl, rfl, rfl⟩
  refine .next (t := sent 0) (o := some (.inl .sent)) rfl ⟨List.mem_cons_self,rfl⟩ ?_
  refine .next (t := revoked) (o := some (.inl .revoked)) rfl ⟨List.mem_cons_self,rfl⟩ ?_
  refine .next (t := fenced) (o := some (.inr .fenced)) rfl ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ ?_
  refine .next (t := late) (o := some (.inr .completed)) rfl
    ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ ?_
  exact .next (o := some (.inl .rejected)) rfl ⟨List.mem_cons_self,rfl⟩ (.here 0 _ _)

theorem no_idemp_allows_duplicate :
    ∃ t, TerminalPath (source true false 0) witness 5 start
      [.inl (.dispatch 0), .inr (), .inr (), .inl (.dispatch 0), .inr ()] t [] ∧
      t.1.2.dup = true ∧ t.1.2.committedKeys = [0,0] := by
  refine ⟨((localFor 0, { committedKeys := [0,0], dup := true }), .receipt 0), ?_, rfl, rfl⟩
  refine .next (t := sent 0) (o := some (.inl .sent)) rfl ⟨List.mem_cons_self,rfl⟩ ?_
  refine .next (t := applied 0) (o := some (.inr .completed)) rfl
    ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ ?_
  refine .next (t := lost 0) (o := none) rfl rfl ?_
  refine .next (t := ((lost 0).1,.pending 0)) (o := some (.inl .sent)) rfl ⟨List.mem_cons_self,rfl⟩ ?_
  exact .next (o := some (.inr .completed)) rfl
    ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ (.here 0 _ _)

private def sentObs : Obs := some (.inl .sent)
private def workedObs (committed : Bool) : Obs :=
  some (.inr (if committed then .completed else .waiting))
private def joinObs (d : Report) : Obs := some (.inr (.joined d))
private def history (committed : Bool) : List Obs :=
  [sentObs, workedObs committed, none, joinObs (if committed then .committed else .notCommitted)]

/-- The recipient poll is unit-valued. Neither recipient memory nor the key
outcome can influence which command a right selection issues. -/
private theorem cut_paths (ack : Bool) (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected (pubRecipient ack) l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let c := publicProjectedTermController (pubRecipient ack) l r sched
    let ctl := projected (pubRecipient ack) l r sched
    ∀ b : Bool, TerminalPath (source true true k) ctl 4 start m
      (joined k (if b then [k] else [])) (c.run m ((history b).map route)) := by
  intro c ctl b
  have poll (xs : List Obs) (i : Nat) (hi : i < 3)
      (eq : (xs.map route).map (pubRecipient ack) = .localReply .sent :: List.replicate i .quiet) :
      ctl.move (c.run m (xs.map route)) = .cont (.inr ()) := by
    have hm : sched.move (c.run m (xs.map route)).2.2 = .cont true := by
      change sched.move ((publicProjectedTermController (pubRecipient ack) l r sched).run m (xs.map route)).2.2 = _
      rw [public_term_scheduler_run, eq]
      exact polls i hi
    let q := c.run m (xs.map route)
    have move := hm
    change sched.move q.2.2 = .cont true at move
    change (publicProjectedTermController (pubRecipient ack) l r sched).move q = _
    simp only [publicProjectedTermController, move]
  have second := poll [sentObs] 0 (by decide) rfl
  have third (b : Bool) := poll [sentObs, workedObs b] 1 (by decide) (by cases b <;> rfl)
  have fourth (b : Bool) := poll [sentObs, workedObs b, none] 2 (by decide) (by cases b <;> rfl)
  have committed : reportFor k (lost k).1.2 = .committed := ite_eq_left List.mem_cons_self
  cases b with
  | false =>
    refine .next (t := sent k) (o := sentObs) send ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := sent k) (o := workedObs false) second ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := ((sent k).1, Vol.idle)) (o := none) (third false) rfl ?_
    exact .next (o := joinObs .notCommitted) (fourth false)
      ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ (.here 0 _ _)
  | true =>
    refine .next (t := sent k) (o := sentObs) send ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := applied k) (o := workedObs true) second
      ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ ?_
    refine .next (t := lost k) (o := none) (third true) rfl ?_
    refine .next (t := joined k [k]) (o := joinObs .committed) (fourth true) ⟨?_,rfl⟩ (.here 0 _ _)
    apply List.Mem.tail _ (List.Mem.tail _ _)
    apply List.mem_singleton.mpr
    change (RecipientReply.joined .committed, joined k [k]) =
      (.joined (reportFor k (lost k).1.2), joined k [k])
    rw [committed]

/-- On this common dispatch/poll cut, withholding just the recipient join
reply defeats either definite stop for every choice of private and public
memory. This does not require the controller to visit this cut. -/
theorem local_only_cannot_justify_stop (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms) (m : M₁ × M₂ × Ms)
    (send : (projected pubLocal l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let c := publicProjectedTermController pubLocal l r sched
    let ctl := projected pubLocal l r sched
    let xs := (history true).map route
    let ys := (history false).map route
    TerminalPath (source true true k) ctl 4 start m (joined k [k]) (c.run m xs) ∧
    TerminalPath (source true true k) ctl 4 start m (joined k []) (c.run m ys) ∧
    xs.map pubLocal = ys.map pubLocal ∧
    ∀ d, (ctl.move (c.run m xs) = .stop d ∨ ctl.move (c.run m ys) = .stop d) →
      ¬ TerminalSafe (source true true k) ctl 4 start m := by
  intro c ctl xs ys
  have paths := cut_paths false k l r sched m send polls
  have x : TerminalPath (source true true k) ctl 4 start m (joined k [k]) (c.run m xs) := paths true
  have y : TerminalPath (source true true k) ctl 4 start m (joined k []) (c.run m ys) := paths false
  have same : xs.map pubLocal = ys.map pubLocal := rfl
  refine ⟨x, y, same, ?_⟩
  intro d stop safe
  have hx : ctl.move (c.run m xs) = .stop d := stop.elim id fun h =>
    public_stop_requires_separation pubLocal l r sched m ys xs rfl same.symm d h
  have hy : ctl.move (c.run m ys) = .stop d :=
    public_stop_requires_separation pubLocal l r sched m xs ys rfl same d hx
  cases d with
  | committed =>
    have truth := safe _ _ y
    rw [hy] at truth
    nomatch truth.2.2
  | notCommitted =>
    have truth := safe _ _ x
    rw [hx] at truth
    have expected : reportFor k (joined k [k]).1.2 = .committed := ite_eq_left List.mem_cons_self
    have bad := expected.symm.trans truth.2.2
    nomatch bad

inductive Phase where | dispatch | poll | done (d : Report)
  deriving DecidableEq
private abbrev Mode := Unit × Unit × Phase

private def localCtl (k : Nat) : Moore LocalCmd (Option LocalReply) Unit :=
  ⟨fun _ => .dispatch k, fun _ _ => ()⟩
private def recipientCtl : Moore Unit RecipientReply Unit :=
  ⟨fun _ => (), fun _ _ => ()⟩
private def scheduler : Moore (Action Bool Report) Public Phase where
  move
    | .dispatch => .cont false
    | .poll => .cont true
    | .done d => .stop d
  update p o := match o with
    | .localReply .sent => .poll
    | .joined d => .done d
    | _ => p

private theorem scheduler_polls (i : Nat) :
    scheduler.move (scheduler.run Phase.dispatch (.localReply .sent :: List.replicate i .quiet)) = .cont true := by
  change scheduler.move (scheduler.run Phase.poll (List.replicate i .quiet)) = _
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ]
    exact ih

def controller (k : Nat) := projected (pubRecipient true) (localCtl k) recipientCtl scheduler
def initialMode : Mode := ((), (), .dispatch)

-- The finite control certificate fixes one launch key, independently of the
-- unbounded-key, arbitrary-controller invariant. Include all poll crash rows.
private def cert : List (State × Mode) :=
  [(start, initialMode)] ++ [[],[0]].flatMap fun keys =>
    ([false,true].flatMap fun f => [Vol.idle,.pending 0,.receipt 0].map fun w =>
      (((localFor 0, { revoked := f, committedKeys := keys }), w), (), (), .poll)) ++
    [Vol.idle,.receipt 0].map fun w =>
      (joined 0 keys w, (), (), .done (reportFor 0 (joined 0 keys w).1.2))

def supplyB (_ : State) (a : Cmd) (o : Obs) (_ : State) : Bool :=
  match a, o with
  | .inr _, some (.inr .completed) | .inr _, some (.inr (.joined _)) => true
  | _, _ => false

private def rank (p : State × Mode) : Nat :=
  if discharged p.1 then 0 else
  match p.2.2.2, p.1.2 with
  | .dispatch, _ | _, .pending _ => 2
  | _, _ => 1

set_option maxRecDepth 4096 in
theorem terminal_certified :
    certifyTerminalInitial (enumeration true true 0) (controller 0) cert [start] initialMode = true := by decide

set_option maxRecDepth 4096 in
theorem obligation_certified :
    certifyObligationInitial (enumeration true true 0) (controller 0) cert rank discharged supplyB
      [start] initialMode = true := by decide

theorem terminal_sound (n : Nat) : TerminalSafe (source true true 0) (controller 0) n start initialMode :=
  certifyTerminalInitial_sound (termCorresponds true true 0) terminal_certified start List.mem_cons_self n

theorem obligation_sound :
    (∀ z q, ¬ SupplyPath (source true true 0) (controller 0) (fun s a o t => supplyB s a o t = true)
      (fun s => discharged s ≠ true) 2 start initialMode z q) ∧
    (∀ n t q d, TerminalPath (source true true 0) (controller 0) n start initialMode t q →
      (controller 0).move q = .stop d →
      ∃ p r u v, p + r = n ∧ TerminalPath (source true true 0) (controller 0) p start initialMode u v ∧
        discharged u = true ∧ TerminalPath (source true true 0) (controller 0) r u v t q) := by
  obtain ⟨bounded, stop⟩ := certifyObligationInitial_sound (termCorresponds true true 0)
    (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) obligation_certified start List.mem_cons_self
  exact ⟨fun z q => bounded 2 z q (Nat.le_refl _), stop⟩

/-- Both reports are genuinely reached for each launch key: a crash may
erase the receipt after the effect, or erase the still-pending dispatch. -/
theorem stop_reachable_and_truthful (k : Nat) (d : Report) :
    ∃ t q, TerminalPath (source true true k) (controller k) 4 start initialMode t q ∧
      (controller k).move q = .stop d ∧ (source true true k).terminal t d := by
  have paths := cut_paths true k (localCtl k) recipientCtl scheduler initialMode rfl (fun i _ => scheduler_polls i)
  cases d with
  | committed =>
    exact ⟨joined k [k], ((),(),.done .committed), paths true, rfl, rfl, rfl, ite_eq_left List.mem_cons_self⟩
  | notCommitted =>
    exact ⟨joined k [], ((),(),.done .notCommitted), paths false, rfl, rfl, rfl, rfl⟩

end SourceOracle.RemoteDelegation
