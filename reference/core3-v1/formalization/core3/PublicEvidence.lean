import RemoteDelegation

namespace SourceOracle
open Core3 (Moore)

/-- Exact observations on actual continuing transitions; unlike TerminalPath,
    the index records the precise number and content of the observations. -/
inductive ObsPath (src : TermSource S A O D) (ctl : Moore (Action A D) O M) :
    List O → S → M → S → M → Prop where
  | here (s : S) (m : M) : ObsPath src ctl [] s m s m
  | next {s t z m q a o xs} : ctl.move m = .cont a → src.step s a o t →
      ObsPath src ctl xs t (ctl.update m o) z q → ObsPath src ctl (o :: xs) s m z q

theorem ObsPath.endpoint_run {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {xs s m t q} (p : ObsPath src ctl xs s m t q) : q = ctl.run m xs := by
  induction p with
  | here => rfl
  | next _ _ _ ih => exact ih

theorem ObsPath.toTerminalPath {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {xs s m t q} (p : ObsPath src ctl xs s m t q) :
    ∀ n, xs.length ≤ n → TerminalPath src ctl n s m t q := by
  induction p with
  | here => intro n _; exact .here n _ _
  | next move edge _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => exact .next move edge (ih n (Nat.le_of_succ_le_succ h))

theorem TerminalPath.toObsPath {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {n s m t q} (p : TerminalPath src ctl n s m t q) :
    ∃ xs, xs.length ≤ n ∧ ObsPath src ctl xs s m t q := by
  induction p with
  | here => exact ⟨[], Nat.zero_le _, .here _ _⟩
  | next move edge _ ih =>
    obtain ⟨xs, h, path⟩ := ih
    exact ⟨_ :: xs, Nat.succ_le_succ h, .next move edge path⟩

/-- A public history is compatible if some actual exact observation path
    projects to it. This is possibilistic evidence, not a probability. -/
def PublicCompatible (src : TermSource S A O D) (ctl : Moore (Action A D) O M)
    (pub : O → P) (s : S) (m : M) (history : List P) (t : S) : Prop :=
  ∃ xs q, xs.map pub = history ∧ ObsPath src ctl xs s m t q

/-- A report is justified independently of the scheduler: every endpoint
    compatible with the public evidence satisfies the terminal predicate. -/
def JustifiesStop (src : TermSource S A O D) (ctl : Moore (Action A D) O M)
    (pub : O → P) (s : S) (m : M) (history : List P) (d : D) : Prop :=
  ∀ t, PublicCompatible src ctl pub s m history t → src.terminal t d

/-- Input reindexing covers routed crash observations as well as ordinary
    projected controllers. Readiness is required at every reachable continuing
    state, independently of the information needed to justify a stop. -/
theorem public_terminalSafe_iff_justified_at
    (src : TermSource S (A₁ ⊕ A₂) O D) (route : O → O₁ ⊕ O₂)
    (pub : O₁ ⊕ O₂ → P) (l : Moore A₁ O₁ M₁) (r : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) P Ms) (n : Nat) (s : S) (m : M₁ × M₂ × Ms) :
    let c := publicProjectedTermController pub l r sched
    let ctl := c.map id (fun _ o => route o)
    TerminalSafe src ctl n s m ↔
      (∀ history, history.length ≤ n → ∀ d,
        sched.move (sched.run m.2.2 history) = .stop d →
        JustifiesStop src ctl (fun o => pub (route o)) s m history d) ∧
      (∀ xs t q a, xs.length ≤ n → ObsPath src ctl xs s m t q →
        ctl.move q = .cont a → Ready src.toSource t a) := by
  intro c ctl
  have runRoute (m : M₁ × M₂ × Ms) (xs : List O) :
      ctl.run m xs = c.run m (xs.map route) := by
    induction xs generalizing m with
    | nil => rfl
    | cons x xs ih => exact ih _
  have schedRun (xs : List O) : (ctl.run m xs).2.2 =
      sched.run m.2.2 (xs.map (fun o => pub (route o))) := by
    rw [runRoute, public_term_scheduler_run]
    rw [List.map_map]
    rfl
  have stopIff (q : M₁ × M₂ × Ms) (d : D) :
      ctl.move q = .stop d ↔ sched.move q.2.2 = .stop d := by
    change c.move q = .stop d ↔ _
    cases h : sched.move q.2.2 with
    | stop d' => simp [c, publicProjectedTermController, h]
    | cont b => cases b <;> simp [c, publicProjectedTermController, h]
  constructor
  · intro safe
    constructor
    · intro history hlen d stop t ⟨xs, q, eq, path⟩
      have len : xs.length ≤ n := by
        rw [← eq, List.length_map] at hlen
        exact hlen
      have truth := safe t q (path.toTerminalPath n len)
      have hm : ctl.move q = .stop d := by
        apply (stopIff q d).mpr
        rw [path.endpoint_run, schedRun, eq]
        exact stop
      rw [hm] at truth
      exact truth
    · intro xs t q a len path move
      have h := safe t q (path.toTerminalPath n len)
      rw [move] at h
      exact h
  · rintro ⟨justified, ready⟩ t q path
    obtain ⟨xs, len, exactPath⟩ := path.toObsPath
    cases hm : ctl.move q with
    | cont a => exact ready xs t q a len exactPath hm
    | stop d =>
      apply justified (xs.map (fun o => pub (route o))) (by simpa only [List.length_map] using len) d
      · rw [← schedRun, ← exactPath.endpoint_run]
        exact (stopIff q d).mp hm
      · exact ⟨xs, q, rfl, exactPath⟩

theorem obsPath_to_terminalPath {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {xs s m t q n} (path : ObsPath src ctl xs s m t q) (bound : xs.length ≤ n) :
    TerminalPath src ctl n s m t q := path.toTerminalPath n bound

theorem terminalPath_to_obsPath {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {n s m t q} (path : TerminalPath src ctl n s m t q) :
    ∃ xs, xs.length ≤ n ∧ ObsPath src ctl xs s m t q := path.toObsPath

/-- Unbounded public evidence criterion for the plain projected controller.
    Quantification over all horizons is still finite-path safety, not liveness. -/
theorem public_terminalSafe_iff_justified
    (src : TermSource S (A₁ ⊕ A₂) (O₁ ⊕ O₂) D)
    (pub : O₁ ⊕ O₂ → P) (l : Moore A₁ O₁ M₁) (r : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) P Ms) (s : S) (m : M₁ × M₂ × Ms) :
    let ctl := publicProjectedTermController pub l r sched
    (∀ n, TerminalSafe src ctl n s m) ↔
      (∀ history d, sched.move (sched.run m.2.2 history) = .stop d →
        JustifiesStop src ctl pub s m history d) ∧
      (∀ xs t q a, ObsPath src ctl xs s m t q →
        ctl.move q = .cont a → Ready src.toSource t a) := by
  intro ctl
  have bounded (n : Nat) := public_terminalSafe_iff_justified_at src id pub l r sched n s m
  constructor
  · intro safe
    constructor
    · intro history d stop
      exact (bounded history.length).mp (safe history.length) |>.1 history (Nat.le_refl _) d stop
    · intro xs t q a path move
      exact (bounded xs.length).mp (safe xs.length) |>.2 xs t q a (Nat.le_refl _) path move
  · rintro ⟨justified, ready⟩ n
    apply (bounded n).mpr
    exact ⟨fun history _ d stop => justified history d stop,
      fun xs t q a _ path move => ready xs t q a path move⟩

namespace RemotePublicEvidence
open RemoteDelegation

/-- Route the environment-crash observation to the addressed projected peer. -/
def route : Obs → Routed
  | none => .inl none
  | some (.inl o) => .inl (some o)
  | some (.inr o) => .inr o

def projected (pub : Routed → Public) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms) :=
  (publicProjectedTermController pub l r sched).map id (fun _ o => route o)

def sentState (k : Nat) : State := (({ active := some k }, {}), .pending k)
def appliedState (k : Nat) : State :=
  (({ active := some k }, { committedKeys := [k] }), .receipt k)
def lostState (k : Nat) : State := ((appliedState k).1, .idle)
def joinedState (k : Nat) (keys : List Nat) : State :=
  (({ active := some k }, { revoked := true, joined := true, committedKeys := keys }), .idle)

def cutHistory (b : Bool) : List Obs :=
  [some (.inl .sent), some (.inr (if b then .completed else .waiting)), none,
    some (.inr (.joined (if b then .committed else .notCommitted)))]

/-- The two endpoints arise from exact paths, not merely from equality of
    controller modes; the private recipient observations differ. -/
theorem local_cut_compatible (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected pubLocal l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let ctl := projected pubLocal l r sched
    ∀ b : Bool, ObsPath (source true true k) ctl (cutHistory b) start m
      (joinedState k (if b then [k] else [])) (ctl.run m (cutHistory b)) := by
  intro ctl b
  let c := publicProjectedTermController pubLocal l r sched
  have poll (xs : List Obs) (i : Nat) (hi : i < 3)
      (eq : (xs.map route).map pubLocal = .localReply .sent :: List.replicate i .quiet) :
      ctl.move (ctl.run m xs) = .cont (.inr ()) := by
    have runRoute (m' : M₁ × M₂ × Ms) (ys : List Obs) :
        ctl.run m' ys = c.run m' (ys.map route) := by
      induction ys generalizing m' with
      | nil => rfl
      | cons x ys ih => exact ih _
    have hm : sched.move (ctl.run m xs).2.2 = .cont true := by
      rw [runRoute, public_term_scheduler_run, eq]
      exact polls i hi
    change c.move (ctl.run m xs) = _
    simp only [c, publicProjectedTermController, hm]
  have second := poll [some (.inl .sent)] 0 (by decide) rfl
  have third (b : Bool) := poll [some (.inl .sent),
    some (.inr (if b then .completed else .waiting))] 1 (by decide) (by cases b <;> rfl)
  have fourth (b : Bool) := poll [some (.inl .sent),
    some (.inr (if b then .completed else .waiting)), none] 2 (by decide) (by cases b <;> rfl)
  cases b with
  | false =>
    refine .next (t := sentState k) send ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := sentState k) second ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := ((sentState k).1, Vol.idle)) (third false) rfl ?_
    exact .next (fourth false) ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ (.here _ _)
  | true =>
    refine .next (t := sentState k) send ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := appliedState k) second ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ ?_
    refine .next (t := lostState k) (third true) rfl ?_
    refine .next (t := joinedState k [k]) (fourth true) ⟨?_,rfl⟩ (.here _ _)
    apply List.Mem.tail _ (List.Mem.tail _ _)
    apply List.mem_singleton.mpr
    change (RecipientReply.joined .committed, joinedState k [k]) =
      (.joined (if k ∈ [k] then .committed else .notCommitted), joinedState k [k])
    rw [ite_eq_left List.mem_cons_self]

/-- Hiding recipient outcomes leaves both opposite truthful reports compatible
    with the same public dispatch/poll history. -/
theorem local_cut_not_justified (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected pubLocal l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let ctl := projected pubLocal l r sched
    ∀ d, ¬ JustifiesStop (source true true k) ctl (fun o => pubLocal (route o))
      start m ((cutHistory true).map (fun o => pubLocal (route o))) d := by
  intro ctl d justified
  have paths := local_cut_compatible k l r sched m send polls
  cases d with
  | committed =>
    have bad := justified (joinedState k []) ⟨cutHistory false, _, rfl, paths false⟩
    nomatch bad.2.2
  | notCommitted =>
    have bad := justified (joinedState k [k]) ⟨cutHistory true, _, rfl, paths true⟩
    have expected : (if k ∈ [k] then Report.committed else Report.notCommitted) = .committed :=
      ite_eq_left List.mem_cons_self
    have wrong := bad.2.2
    change (if k ∈ [k] then Report.committed else Report.notCommitted) = .notCommitted at wrong
    rw [expected] at wrong
    cases wrong

/-- Both compatible endpoints satisfy their respective opposite reports. -/
theorem local_cut_opposite_reports (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected pubLocal l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let ctl := projected pubLocal l r sched
    let pub := fun o => pubLocal (route o)
    let history := (cutHistory true).map pub
    PublicCompatible (source true true k) ctl pub start m history (joinedState k [k]) ∧
    PublicCompatible (source true true k) ctl pub start m history (joinedState k []) ∧
    (source true true k).terminal (joinedState k [k]) .committed ∧
    (source true true k).terminal (joinedState k []) .notCommitted := by
  intro ctl pub history
  have paths := local_cut_compatible k l r sched m send polls
  refine ⟨⟨cutHistory true, _, rfl, paths true⟩,
    ⟨cutHistory false, _, rfl, paths false⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl, ite_eq_left List.mem_cons_self⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem local_cut_stop_not_safe (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected pubLocal l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true)
    (d : Report)
    (stop : sched.move (sched.run m.2.2
      ((cutHistory true).map (fun o => pubLocal (route o)))) = .stop d) :
    ¬ TerminalSafe (source true true k) (projected pubLocal l r sched) 4 start m := by
  intro safe
  have justified := (public_terminalSafe_iff_justified_at (source true true k) route pubLocal
    l r sched 4 start m).mp safe
  exact local_cut_not_justified k l r sched m send polls d
    (justified.1 _ (by decide) d stop)

/-- The original Phase 13 paired-path obstruction agrees with the exact
    history-indexed cut above, including the observation input routing. -/
theorem local_cut_original_stop_not_safe (k : Nat) (l : Moore LocalCmd (Option LocalReply) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected pubLocal l r sched).move m = .cont (.inl (.dispatch k)))
    (polls : ∀ i < 3, sched.move (sched.run m.2.2 (.localReply .sent :: List.replicate i .quiet)) = .cont true)
    (d : Report)
    (stop : (publicProjectedTermController pubLocal l r sched).move
      ((publicProjectedTermController pubLocal l r sched).run m ((cutHistory true).map route)) = .stop d) :
    ¬ TerminalSafe (source true true k) (projected pubLocal l r sched) 4 start m := by
  obtain ⟨_, _, _, impossible⟩ := local_only_cannot_justify_stop k l r sched m send polls
  exact impossible d (Or.inl stop)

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

/-- Any projected presentation of the certified joined controller inherits
    justified public stops and readiness, including its crash input routing. -/
theorem joined_public_sufficiency
    (l : Moore LocalCmd (Option LocalReply) Unit) (r : Moore Unit RecipientReply Unit)
    (sched : Moore (Action Bool Report) Public Phase) (n : Nat)
    (m : Unit × Unit × Phase)
    (same : projected (pubRecipient true) l r sched = controller 0)
    (initial : m = initialMode) :
    (∀ history, history.length ≤ n → ∀ d,
      sched.move (sched.run m.2.2 history) = .stop d →
      JustifiesStop (source true true 0) (projected (pubRecipient true) l r sched)
        (fun o => pubRecipient true (route o)) start m history d) ∧
    (∀ xs t q a, xs.length ≤ n →
      ObsPath (source true true 0) (projected (pubRecipient true) l r sched) xs start m t q →
      (projected (pubRecipient true) l r sched).move q = .cont a →
      Ready (source true true 0).toSource t a) := by
  apply (public_terminalSafe_iff_justified_at (source true true 0) route (pubRecipient true)
    l r sched n start m).mp
  rw [show (publicProjectedTermController (pubRecipient true) l r sched).map
    id (fun _ o => route o) = controller 0 from same, initial]
  exact terminal_sound n

/-- Concrete Phase 13 scheduler: this presentation is definitionally the
    certified controller, so the evidence result has no presentation premise. -/
theorem joined_public_justified (n : Nat) :
    (∀ history, history.length ≤ n → ∀ d,
      scheduler.move (scheduler.run initialMode.2.2 history) = .stop d →
      JustifiesStop (source true true 0) (controller 0)
        (fun o => pubRecipient true (route o)) start initialMode history d) ∧
    (∀ xs t q a, xs.length ≤ n →
      ObsPath (source true true 0) (controller 0) xs start initialMode t q →
      (controller 0).move q = .cont a → Ready (source true true 0).toSource t a) :=
  joined_public_sufficiency (localCtl 0) recipientCtl scheduler n initialMode rfl rfl

/-- Both decisions are witnessed by actual certified-protocol executions. -/
theorem joined_both_stops (k : Nat) :
    (∃ t q, TerminalPath (source true true k) (controller k) 4 start initialMode t q ∧
      (controller k).move q = .stop .committed ∧ (source true true k).terminal t .committed) ∧
    (∃ t q, TerminalPath (source true true k) (controller k) 4 start initialMode t q ∧
      (controller k).move q = .stop .notCommitted ∧ (source true true k).terminal t .notCommitted) :=
  ⟨stop_reachable_and_truthful k .committed, stop_reachable_and_truthful k .notCommitted⟩

end RemotePublicEvidence

namespace DurableInFlight
open RemoteDelegation

/-- The queue belongs to durable recipient-side state. `localVol` is only
    local scratch and is the sole component erased by a local crash. -/
structure Durable where
  launched : Bool := false
  recipientQueue : Option Nat := none
  recipient : Recipient := {}
  deriving DecidableEq

abbrev State := Durable × Option Nat
abbrev Cmd := Nat ⊕ Unit
abbrev Reply := Unit ⊕ RecipientReply
abbrev Obs := Option Reply

def start : State := ({}, none)

def dispatch (s : State) (k : Nat) : Unit × State :=
  if s.1.launched || s.1.recipient.revoked then ((), s)
  else ((), ({ s.1 with launched := true, recipientQueue := some k }, some k))

def reportFor (k : Nat) (r : Recipient) : Report :=
  if k ∈ r.committedKeys then .committed else .notCommitted

/-- Polling may defer, install a recipient fence, or actually complete/join.
    Completing a fenced request drains it without performing the effect. -/
def recipientRows (key : Nat) (s : State) : List (RecipientReply × State) :=
  [(.waiting, s),
   (.fenced, ({ s.1 with recipient := { s.1.recipient with revoked := true } }, s.2)),
   match s.1.recipientQueue with
   | some k =>
     match remoteCommit true true s.1.recipient k with
     | none => (.completed, ({ s.1 with recipientQueue := none }, s.2))
     | some r => (.completed, ({ s.1 with recipientQueue := none, recipient := r }, s.2))
   | none => (.joined (reportFor key s.1.recipient),
     ({ s.1 with recipient := { s.1.recipient with revoked := true, joined := true } }, s.2))]

private def peer (rows : State → A → List (O × State)) : Source (State × Unit) A O where
  step s a o t := (o,t.1) ∈ rows s.1 a
  permitted _ _ := True
private def peerEnum (rows : State → A → List (O × State)) : Enumeration (State × Unit) A O where
  successors s a := (rows s.1 a).map fun (o,t) => (o,t,())
  permitted _ _ := true
private theorem peer_rows (rows : State → A → List (O × State)) :
    Corresponds (peer rows) (peerEnum rows) := by
  constructor
  · rintro ⟨s, ⟨⟩⟩ a o ⟨t, ⟨⟩⟩
    simp [peer, peerEnum, List.mem_map]
  · exact fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩

private def localRows (s : State) (k : Nat) := [dispatch s k]
private def remoteRows (key : Nat) (s : State) (_ : Unit) := recipientRows key s
private def pack (s : State) : State × Unit × Unit := (s, (), ())

def discharged (s : State) : Bool := s.1.recipient.joined
def truthful (key : Nat) (s : State) (d : Report) : Prop :=
  discharged s = true ∧ s.1.recipient.revoked = true ∧ reportFor key s.1.recipient = d

private def base (key : Nat) : TermSource State Cmd Reply Report where
  step s a o t := (sharedComposeSource (peer localRows) (peer (remoteRows key))).step (pack s) a o (pack t)
  permitted s a := (sharedComposeSource (peer localRows) (peer (remoteRows key))).permitted (pack s) a
  terminal := truthful key

private def table (key : Nat) : TermEnum State Cmd Reply Report where
  successors s a := ((sharedComposeEnum (peerEnum localRows) (peerEnum (remoteRows key))).successors
    (pack s) a).map fun (o,t) => (o,t.1)
  permitted s a := (sharedComposeEnum (peerEnum localRows) (peerEnum (remoteRows key))).permitted (pack s) a
  terminal s d := (discharged s && s.1.recipient.revoked) && decide (reportFor key s.1.recipient = d)

def source (key : Nat) := envCrashTermSource (base key) none
def enumeration (key : Nat) := envCrashTermEnum (table key) none

theorem termCorresponds (key : Nat) : TermCorresponds (source key) (enumeration key) := by
  apply envCrash_termCorresponds
  have rows := sharedCompose_corresponds (peer_rows localRows) (peer_rows (remoteRows key))
  refine ⟨⟨?_, fun s a => rows.2 (pack s) a⟩, ?_⟩
  · intro s a o t
    change ((o,t) ∈ ((sharedComposeEnum (peerEnum localRows) (peerEnum (remoteRows key))).successors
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

/-- Every finite execution, for an arbitrary controller and arbitrary
    dispatched natural keys, preserves the recipient's at-most-once log. -/
theorem durableInFlight_at_most_once (query : Nat) {ctl : Moore (Action Cmd Report) Obs M}
    {n m t q} (path : TerminalPath (source query) ctl n start m t q) :
    t.1.recipient.orphan = false ∧ t.1.recipient.dup = false ∧
      ∀ k : Nat, t.1.recipient.committedKeys.count k ≤ 1 := by
  have h := envCrash_durable_invariant_terminalPath (src := base query)
    (I := fun d => clean d.recipient) none (by
      intro s a o t edge hs
      cases a <;> cases o
      · have eq : (_, t) = dispatch s _ := List.mem_singleton.mp edge.1
        rw [congrArg (fun p : Unit × State => p.2.1.recipient) eq]
        unfold dispatch
        split <;> exact hs
      · exact False.elim edge
      · exact False.elim edge
      · have mem : (_, t) ∈ recipientRows query s := edge.1
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq; exact hs
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq; exact hs
        have eq := List.mem_singleton.mp mem
        rw [congrArg (fun p : RecipientReply × State => p.2.1.recipient) eq]
        cases hq : s.1.recipientQueue with
        | none => simpa only [recipientRows, hq] using hs
        | some k =>
          cases hc : remoteCommit true true s.1.recipient k with
          | none => simpa only [recipientRows, hq, hc] using hs
          | some r => simpa only [recipientRows, hq, hc] using commit_clean hs hc) path
    ⟨rfl, rfl, .nil⟩
  exact ⟨h.1, h.2.1, List.nodup_iff_count.mp h.2.2⟩

def route : Obs → Option Unit ⊕ RecipientReply
  | none => .inl none
  | some (.inl o) => .inl (some o)
  | some (.inr o) => .inr o

def pub (ack : Bool) : Option Unit ⊕ RecipientReply → Public
  | .inl (some _) => .localReply .sent
  | .inr (.joined d) => if ack then .joined d else .quiet
  | _ => .quiet

def projected (ack : Bool) (l : Moore Nat (Option Unit) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms) :=
  (publicProjectedTermController (pub ack) l r sched).map id (fun _ o => route o)

def sent (k : Nat) : State := ({ launched := true, recipientQueue := some k }, some k)
def crashed (k : Nat) : State := ((sent k).1, none)
def completed (k : Nat) : State :=
  ({ launched := true, recipient := { committedKeys := [k] } }, none)
def fencedPending (k : Nat) : State :=
  ({ launched := true, recipientQueue := some k, recipient := { revoked := true } }, none)
def settled (k : Nat) (b : Bool) : State :=
  ({ launched := true, recipient := { revoked := true, committedKeys := if b then [k] else [] } }, none)
def joined (k : Nat) (b : Bool) : State :=
  ({ launched := true, recipient := { revoked := true, joined := true, committedKeys := if b then [k] else [] } }, none)

/-- The local crash cannot erase the independently retained in-flight item. -/
theorem crash_retains_queue (k : Nat) (a : Cmd) :
    (source k).step (sent k) a none (crashed k) ∧
    (crashed k).1.recipientQueue = some k ∧ (crashed k).2 = none :=
  ⟨rfl, rfl, rfl⟩

private def wordController : Moore (Action Cmd Report) Obs (List Cmd) :=
  ⟨fun m => .cont (m.headD (.inr ())), fun m _ => m.drop 1⟩

/-- Dispatch is followed by a local crash and an actual recipient commit.
    The durable queue survives the crash and the effect log contains the key. -/
theorem post_crash_remote_commit (k : Nat) :
    ObsPath (source k) wordController [some (.inl ()), none, some (.inr .completed)]
      start [.inl k, .inr (), .inr ()] (completed k) [] ∧
    (completed k).1.recipient.committedKeys = [k] := by
  refine ⟨?_, rfl⟩
  refine .next (t := sent k) rfl ⟨List.mem_cons_self, rfl⟩ ?_
  refine .next (t := crashed k) rfl rfl ?_
  exact .next rfl ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self), rfl⟩ (.here _ _)

def cutHistory (b : Bool) : List Obs :=
  [some (.inl ()), none,
   some (.inr (if b then .completed else .fenced)),
   some (.inr (if b then .fenced else .completed)),
   some (.inr (.joined (if b then .committed else .notCommitted)))]

theorem cut_paths (ack : Bool) (k : Nat) (l : Moore Nat (Option Unit) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected ack l r sched).move m = .cont (.inl k))
    (polls : ∀ i < 4, sched.move (sched.run m.2.2
      (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let ctl := projected ack l r sched
    ∀ b : Bool, ObsPath (source k) ctl (cutHistory b) start m (joined k b)
      (ctl.run m (cutHistory b)) := by
  intro ctl b
  let c := publicProjectedTermController (pub ack) l r sched
  have poll (xs : List Obs) (i : Nat) (hi : i < 4)
      (eq : (xs.map route).map (pub ack) = .localReply .sent :: List.replicate i .quiet) :
      ctl.move (ctl.run m xs) = .cont (.inr ()) := by
    have runRoute (m' : M₁ × M₂ × Ms) (ys : List Obs) :
        ctl.run m' ys = c.run m' (ys.map route) := by
      induction ys generalizing m' with
      | nil => rfl
      | cons x ys ih => exact ih _
    have hm : sched.move (ctl.run m xs).2.2 = .cont true := by
      rw [runRoute, public_term_scheduler_run, eq]
      exact polls i hi
    change c.move (ctl.run m xs) = _
    simp only [c, publicProjectedTermController, hm]
  have p1 := poll [some (.inl ())] 0 (by decide) rfl
  have p2 := poll [some (.inl ()), none] 1 (by decide) rfl
  have p3 (b : Bool) := poll [some (.inl ()), none,
    some (.inr (if b then .completed else .fenced))] 2 (by decide) (by cases b <;> rfl)
  have p4 (b : Bool) := poll [some (.inl ()), none,
    some (.inr (if b then .completed else .fenced)),
    some (.inr (if b then .fenced else .completed))] 3 (by decide) (by cases b <;> rfl)
  cases b with
  | false =>
    refine .next (t := sent k) send ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := crashed k) p1 rfl ?_
    refine .next (t := fencedPending k) p2 ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ ?_
    refine .next (t := settled k false) (p3 false)
      ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ ?_
    exact .next (t := joined k false) (p4 false)
      ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ (.here _ _)
  | true =>
    refine .next (t := sent k) send ⟨List.mem_cons_self,rfl⟩ ?_
    refine .next (t := crashed k) p1 rfl ?_
    refine .next (t := completed k) p2
      ⟨List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self),rfl⟩ ?_
    refine .next (t := settled k true) (p3 true) ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ ?_
    refine .next (t := joined k true) (p4 true) ⟨?_,rfl⟩ (.here _ _)
    apply List.Mem.tail _ (List.Mem.tail _ _)
    apply List.mem_singleton.mpr
    change (RecipientReply.joined .committed, joined k true) =
      (.joined (if k ∈ [k] then .committed else .notCommitted), joined k true)
    rw [ite_eq_left List.mem_cons_self]

theorem local_cut_not_justified (k : Nat) (l : Moore Nat (Option Unit) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected false l r sched).move m = .cont (.inl k))
    (polls : ∀ i < 4, sched.move (sched.run m.2.2
      (.localReply .sent :: List.replicate i .quiet)) = .cont true) :
    let ctl := projected false l r sched
    let projection := fun o => pub false (route o)
    let history := (cutHistory true).map projection
    PublicCompatible (source k) ctl projection start m history (joined k true) ∧
    PublicCompatible (source k) ctl projection start m history (joined k false) ∧
    (source k).terminal (joined k true) .committed ∧
    (source k).terminal (joined k false) .notCommitted ∧
    ∀ d, ¬ JustifiesStop (source k) ctl projection start m history d := by
  intro ctl projection history
  have paths := cut_paths false k l r sched m send polls
  refine ⟨⟨cutHistory true, _, rfl, paths true⟩, ⟨cutHistory false, _, rfl, paths false⟩,
    ⟨rfl, rfl, ite_eq_left List.mem_cons_self⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro d justified
  cases d with
  | committed =>
    have bad := justified (joined k false) ⟨cutHistory false, _, rfl, paths false⟩
    nomatch bad.2.2
  | notCommitted =>
    have bad := justified (joined k true) ⟨cutHistory true, _, rfl, paths true⟩
    have wrong := bad.2.2
    change (if k ∈ [k] then Report.committed else Report.notCommitted) = .notCommitted at wrong
    rw [ite_eq_left List.mem_cons_self] at wrong
    cases wrong

theorem local_cut_stop_not_safe (k : Nat) (l : Moore Nat (Option Unit) M₁)
    (r : Moore Unit RecipientReply M₂) (sched : Moore (Action Bool Report) Public Ms)
    (m : M₁ × M₂ × Ms)
    (send : (projected false l r sched).move m = .cont (.inl k))
    (polls : ∀ i < 4, sched.move (sched.run m.2.2
      (.localReply .sent :: List.replicate i .quiet)) = .cont true)
    (d : Report) (stop : sched.move (sched.run m.2.2
      ((cutHistory true).map (fun o => pub false (route o)))) = .stop d) :
    ¬ TerminalSafe (source k) (projected false l r sched) 5 start m := by
  intro safe
  have justified := (public_terminalSafe_iff_justified_at (source k) route (pub false)
    l r sched 5 start m).mp safe
  exact (local_cut_not_justified k l r sched m send polls).2.2.2.2 d
    (justified.1 _ (by decide) d stop)

private abbrev Mode := Unit × Unit × Phase
private def localCtl (k : Nat) : Moore Nat (Option Unit) Unit :=
  ⟨fun _ => k, fun _ _ => ()⟩
private def recipientCtl : Moore Unit RecipientReply Unit :=
  ⟨fun _ => (), fun _ _ => ()⟩
private abbrev scheduler := RemotePublicEvidence.scheduler

private theorem scheduler_polls (i : Nat) :
    scheduler.move (scheduler.run Phase.dispatch (.localReply .sent :: List.replicate i .quiet)) = .cont true := by
  change scheduler.move (scheduler.run Phase.poll (List.replicate i .quiet)) = _
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ]
    exact ih

def controller (k : Nat) := projected true (localCtl k) recipientCtl scheduler
def initialMode : Mode := ((), (), .dispatch)

/-- Both reports occur on actual dispatch/crash/completion-or-fence/join
    executions; the post-crash completion is an actual recipient action. -/
theorem durableInFlight_stop_reachable_and_truthful (k : Nat) (d : Report) :
    ∃ t q, TerminalPath (source k) (controller k) 5 start initialMode t q ∧
      (controller k).move q = .stop d ∧ (source k).terminal t d := by
  have paths := cut_paths true k (localCtl k) recipientCtl scheduler initialMode rfl
    (fun i _ => scheduler_polls i)
  cases d with
  | committed =>
    exact ⟨joined k true, ((),(),.done .committed), (paths true).toTerminalPath 5 (by decide),
      rfl, rfl, rfl, ite_eq_left List.mem_cons_self⟩
  | notCommitted =>
    exact ⟨joined k false, ((),(),.done .notCommitted), (paths false).toTerminalPath 5 (by decide),
      rfl, rfl, rfl, rfl⟩

-- This finite certificate fixes launch key zero; the all-key invariant above
-- does not depend on this finite control instance.
private def cert : List (State × Mode) :=
  [(start, initialMode)] ++
  ([none, some 0].flatMap fun queue =>
    [[], [0]].flatMap fun keys =>
    [false, true].flatMap fun fenced =>
    [none, some 0].map fun vol =>
      (({ launched := true, recipientQueue := queue, recipient := { revoked := fenced, committedKeys := keys } }, vol),
        (), (), Phase.poll)) ++
  ([[], [0]].flatMap fun keys =>
    [none, some 0].map fun vol =>
      (({ launched := true, recipient := { revoked := true, joined := true, committedKeys := keys } }, vol),
        (), (), Phase.done (reportFor 0 { committedKeys := keys })))

def supplyB (_ : State) (a : Cmd) (o : Obs) (_ : State) : Bool :=
  match a, o with
  | .inr _, some (.inr .completed) | .inr _, some (.inr (.joined _)) => true
  | _, _ => false

private def rank (p : State × Mode) : Nat :=
  if discharged p.1 then 0 else
  match p.2.2.2, p.1.1.recipientQueue with
  | .dispatch, _ | _, some _ => 2
  | _, none => 1

set_option maxRecDepth 4096 in
theorem terminal_certified :
    certifyTerminalInitial (enumeration 0) (controller 0) cert [start] initialMode = true := by decide

set_option maxRecDepth 4096 in
theorem obligation_certified :
    certifyObligationInitial (enumeration 0) (controller 0) cert rank discharged supplyB
      [start] initialMode = true := by decide

theorem terminal_sound (n : Nat) : TerminalSafe (source 0) (controller 0) n start initialMode :=
  certifyTerminalInitial_sound (termCorresponds 0) terminal_certified start List.mem_cons_self n

theorem obligation_sound :
    (∀ z q, ¬ SupplyPath (source 0) (controller 0) (fun s a o t => supplyB s a o t = true)
      (fun s => discharged s ≠ true) 2 start initialMode z q) ∧
    (∀ n t q d, TerminalPath (source 0) (controller 0) n start initialMode t q →
      (controller 0).move q = .stop d →
      ∃ p r u v, p + r = n ∧ TerminalPath (source 0) (controller 0) p start initialMode u v ∧
        discharged u = true ∧ TerminalPath (source 0) (controller 0) r u v t q) := by
  obtain ⟨bounded, stop⟩ := certifyObligationInitial_sound (termCorresponds 0)
    (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) obligation_certified start List.mem_cons_self
  exact ⟨fun z q => bounded 2 z q (Nat.le_refl _), stop⟩

/-- The executable terminal certificate entails the independent evidence
    criterion for every reachable public stop of the joined controller. -/
theorem joined_public_justified (n : Nat) :
    (∀ history, history.length ≤ n → ∀ d,
      scheduler.move (scheduler.run initialMode.2.2 history) = .stop d →
      JustifiesStop (source 0) (controller 0) (fun o => pub true (route o))
        start initialMode history d) ∧
    (∀ xs t q a, xs.length ≤ n → ObsPath (source 0) (controller 0) xs start initialMode t q →
      (controller 0).move q = .cont a → Ready (source 0).toSource t a) :=
  (public_terminalSafe_iff_justified_at (source 0) route (pub true) (localCtl 0) recipientCtl
    scheduler n start initialMode).mp (terminal_sound n)

end DurableInFlight

end SourceOracle
