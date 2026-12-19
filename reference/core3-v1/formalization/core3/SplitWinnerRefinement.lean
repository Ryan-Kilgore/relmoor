import CompositionalCert
import PublicEvidence
import MultiDelegation

namespace SourceOracle.SplitWinnerRefinement
open Core3 (Moore)
open RemoteDelegation (Recipient Report remoteCommit fenced_rejects)

abbrev Ledger := MultiDelegation.Dur
abbrev Vol := Option (Bool × Nat)
-- The children retain their own completion bits. Only the wire is volatile.
abbrev Dur := Ledger × Bool × Bool
abbrev State := Dur × Vol
abbrev Shared := Ledger × Vol
abbrev Local := Shared × Bool
abbrev Joint := Shared × Bool × Bool

def start : State := (({},false,false),none)

def pack (s : State) : Joint := ((s.1.1,s.2),s.1.2.1,s.1.2.2)
def unpack (s : Joint) : State := ((s.1.1,s.2.1,s.2.2),s.1.2)

inductive Command where
  | grant | refund | dispatch (key : Nat) | commit | installFence | recordWinner | joinAck
  deriving DecidableEq
inductive Reply where
  | waiting | granted | refunded | dispatched | applied | deduplicated | rejected | fenced | recorded
  | joined (report : Report)
  deriving DecidableEq
abbrev Cmd := Command ⊕ Command
abbrev Obs := Option (Reply ⊕ Reply)

private def put (b : Bool) (d : Ledger) (n : Nat) : Ledger :=
  if b then {d with c2Budget := n} else {d with c1Budget := n}
private abbrev held := MultiDelegation.held
abbrev total := MultiDelegation.total

def refund (b : Bool) (d : Ledger) : Ledger :=
  put b {d with parentBudget := d.parentBudget + held b d} 0

theorem refund_idempotent (b : Bool) (d : Ledger) : refund b (refund b d) = refund b d := by
  cases b <;> simp [refund, held, put, MultiDelegation.held]

private def reportFor (key : Nat) (r : Recipient) : Report :=
  if key ∈ r.committedKeys then .committed else .notCommitted

/-- Only `commit` supplies a child completion. A first application leaves an
unacknowledged attempt on the wire; a crash can erase it before bookkeeping. -/
private def act (b : Bool) (query : Nat) (s : Local) : Command → Reply × Local
  | .grant =>
    if held b s.1.1 = 0 then
      match s.1.1.parentBudget with
      | 0 => (.waiting,s)
      | n+1 => (.granted, ((put b {s.1.1 with parentBudget := n} 1,s.1.2),s.2))
    else (.waiting,s)
  | .refund => (.refunded, ((refund b s.1.1,s.1.2),s.2))
  | .dispatch k =>
    if s.1.2 = none ∧ held b s.1.1 ≠ 0 ∧ s.1.1.recipient.joined = false then
      (.dispatched, ((s.1.1,some (b,k)),s.2))
    else (.waiting,s)
  | .commit => match s.1.2 with
    | none => (.waiting,s)
    | some (owner,k) =>
      if owner = b then
        if held b s.1.1 = 0 then (.rejected, ((s.1.1,none),s.2)) else
        match remoteCommit true true s.1.1.recipient k with
        | none => (.rejected, ((s.1.1,none),s.2))
        | some r =>
          if k ∈ s.1.1.recipient.committedKeys then (.deduplicated, ((s.1.1,none),true))
          else (.applied, (({s.1.1 with recipient := r},s.1.2),true))
      else (.waiting,s)
  | .installFence => (.fenced, (({s.1.1 with recipient := {s.1.1.recipient with revoked := true}},s.1.2),s.2))
  | .recordWinner =>
    if s.2 = true ∧ s.1.1.winner = none then (.recorded, (({s.1.1 with winner := some b},s.1.2),s.2))
    else (.waiting,s)
  | .joinAck =>
    if s.1.1.recipient.revoked = true ∧ s.1.2 = none then
      (.joined (reportFor query s.1.1.recipient),
        (({s.1.1 with recipient := {s.1.1.recipient with joined := true}},none),s.2))
    else (.waiting,s)

private def peerEnum (b : Bool) (query : Nat) : Enumeration Local Command Reply where
  successors s a := [(.waiting,s), act b query s a]
  permitted _ _ := true
private def peer (b : Bool) (query : Nat) : Source Local Command Reply where
  step s a o t := (o,t) ∈ (peerEnum b query).successors s a
  permitted _ _ := True
private theorem peer_rows (b : Bool) (key : Nat) : Corresponds (peer b key) (peerEnum b key) :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

private abbrev truth (k : Nat) (s : State) (d : Report) : Prop :=
  s.1.1.recipient.joined = true ∧ s.1.1.recipient.revoked = true ∧ s.2 = none ∧
    reportFor k s.1.1.recipient = d
private def base (k : Nat) : TermSource State Cmd (Reply ⊕ Reply) Report where
  step s a o t := (sharedComposeSource (peer false k) (peer true k)).step (pack s) a o (pack t)
  permitted _ _ := True
  terminal := truth k
private def table (k : Nat) : TermEnum State Cmd (Reply ⊕ Reply) Report where
  successors s a := ((sharedComposeEnum (peerEnum false k) (peerEnum true k)).successors (pack s) a).map
    fun (o,t) => (o,unpack t)
  permitted _ _ := true
  terminal s d := decide (truth k s d)

def source (k : Nat) := envCrashTermSource (base k) none
def enumeration (k : Nat) := envCrashTermEnum (table k) none

theorem termCorresponds (k : Nat) : TermCorresponds (source k) (enumeration k) := by
  apply envCrash_termCorresponds
  have rows := sharedCompose_corresponds (peer_rows false k) (peer_rows true k)
  refine ⟨⟨?_, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩, fun _ _ => decide_eq_true_iff⟩
  intro s a o t
  change (o,t) ∈ (((sharedComposeEnum (peerEnum false k) (peerEnum true k)).successors
    (pack s) a).map fun (o,u) => (o,unpack u)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨o',u⟩, mem, eq⟩
    have e := (rows.1 ..).mp mem
    cases eq
    exact e
  · intro edge
    exact ⟨(o,pack t), (rows.1 ..).mpr edge, rfl⟩

private theorem ledger_path {k : Nat} {ctl : Moore (Action Cmd Report) Obs M}
    {I : Ledger → Prop} (actPreserves : ∀ b s a, I s.1.1 → I (act b k s a).2.1.1)
    {n s m t q} (path : TerminalPath (source k) ctl n s m t q) (init : I s.1.1) : I t.1.1 := by
  refine envCrash_durable_invariant_terminalPath (src := base k) (I := fun d => I d.1) none ?_ path init
  intro s a o t edge hs
  have keep (b : Bool) (l u : Local) (a : Command) (o : Reply) (h : I l.1.1)
      (mem : (o,u) ∈ (peerEnum b k).successors l a) : I u.1.1 := by
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq; exact h
    · rw [congrArg (fun p : Reply × Local => p.2.1.1) (List.mem_singleton.mp mem)]
      exact actPreserves b l a h
  cases a <;> cases o
  · exact keep false _ _ _ _ hs edge.1
  · exact False.elim edge
  · exact False.elim edge
  · exact keep true _ _ _ _ hs edge.1

private theorem total_put (b : Bool) (d : Ledger) (p n : Nat) :
    total (put b {d with parentBudget := p} n) = p + n + held (!b) d := by
  cases b
  · rfl
  · exact Nat.add_right_comm p d.c1Budget n

private theorem total_held (b : Bool) (d : Ledger) :
    total d = d.parentBudget + held b d + held (!b) d := by
  cases b
  · rfl
  · exact Nat.add_right_comm d.parentBudget d.c1Budget d.c2Budget

private theorem total_act (b : Bool) (k : Nat) (s : Local) (a : Command) :
    total (act b k s a).2.1.1 = total s.1.1 := by
  cases a <;> simp only [act]
  · split
    · rename_i hz
      split
      · rfl
      · rename_i n hp
        rw [total_put, total_held b s.1.1, hp, hz]
    · rfl
  · rw [refund, total_put, total_held b s.1.1]
    rfl
  · split <;> rfl
  · repeat' first | rfl | split
  · rfl
  · split <;> rfl
  · split <;> rfl

theorem budget_conservation {k : Nat} {ctl : Moore (Action Cmd Report) Obs M} {n m t q}
    (path : TerminalPath (source k) ctl n start m t q) : total t.1.1 = 2 :=
  ledger_path (I := fun d => total d = 2) (fun b s a h => (total_act b k s a).trans h) path rfl

private abbrev Clean (r : Recipient) := r.dup = false ∧ r.orphan = false ∧ r.committedKeys.Nodup
private theorem clean_commit {r r' : Recipient} {k : Nat} (h : Clean r)
    (success : remoteCommit true true r k = some r') : Clean r' := by
  cases hr : r.revoked
  · by_cases seen : k ∈ r.committedKeys
    · have eq : r = r' := Option.some.inj (by simpa [remoteCommit, hr, seen] using success)
      exact eq ▸ h
    · have eq : some {r with committedKeys := k :: r.committedKeys} = some r' := by
        simpa [remoteCommit, hr, seen] using success
      exact Option.some.inj eq ▸ ⟨h.1,h.2.1,List.nodup_cons.mpr ⟨seen,h.2.2⟩⟩
  · rw [fenced_rejects r k hr true] at success
    exact nomatch success

private theorem clean_act (b : Bool) (k : Nat) (s : Local) (a : Command)
    (h : Clean s.1.1.recipient) : Clean (act b k s a).2.1.1.recipient := by
  cases a <;> simp only [act]
  · split <;> first | exact h | split <;> cases b <;> exact h
  · cases b <;> exact h
  · split <;> exact h
  · split
    · exact h
    · split
      · split
        · exact h
        · split
          · exact h
          · rename_i success
            split
            · exact h
            · exact clean_commit h success
      · exact h
  · exact h
  · split <;> exact h
  · split <;> exact h

theorem split_idemp_prevents_dup_all_keys {key : Nat} {ctl : Moore (Action Cmd Report) Obs M}
    {n m t q} (path : TerminalPath (source key) ctl n start m t q) :
    t.1.1.recipient.dup = false ∧ t.1.1.recipient.orphan = false ∧
      ∀ k : Nat, t.1.1.recipient.committedKeys.count k ≤ 1 := by
  have h := ledger_path (I := fun d => Clean d.recipient) (fun b s a => clean_act b key s a)
    path ⟨rfl,rfl,.nil⟩
  exact ⟨h.1,h.2.1,List.nodup_iff_count.mp h.2.2⟩

private def command (b : Bool) (a : Command) : Cmd := if b then .inr a else .inl a
private def observation (b : Bool) (o : Reply) : Obs := some (if b then .inr o else .inl o)
private def action (b : Bool) (k : Nat) (s : State) (a : Command) : Reply × State :=
  let (o,t) := act b k (pack s |>.1, if b then s.1.2.2 else s.1.2.1) a
  (o, unpack (t.1, if b then s.1.2.1 else t.2, if b then t.2 else s.1.2.2))
private theorem acted (b : Bool) (k : Nat) (s : State) (a : Command) :
    (source k).step s (command b a) (observation b (action b k s a).1) (action b k s a).2 := by
  cases b <;> exact ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩
private theorem waited (b : Bool) (k : Nat) (s : State) (a : Command) :
    (source k).step s (command b a) (observation b .waiting) s := by
  cases b <;> exact ⟨List.mem_cons_self,rfl⟩

private def word : Moore (Action Cmd Report) Obs (List Cmd) :=
  ⟨fun xs => .cont (xs.headD (.inl .commit)), fun xs _ => xs.drop 1⟩
private def perform (b : Bool) (s : State) (a : Command) := (action b 0 s a).2
private def credited := perform false start .grant
private def pending := perform false credited (.dispatch 0)
private def applied := perform false pending .commit
private def lost : State := (applied.1,none)

/-- The exact `.applied` edge belongs to child 1. Child 2 only deduplicates;
its own completion bit nevertheless authorizes its separate winner record. -/
theorem split_commit_winner_divergence :
    ∃ t, ObsPath (source 0) word
      [observation false .granted, observation true .granted, observation false .dispatched,
       observation false .applied, none, observation true .dispatched,
       observation true .deduplicated, observation true .recorded]
      start [.inl .grant,.inr .grant,.inl (.dispatch 0),.inl .commit,.inl .recordWinner,
        .inr (.dispatch 0),.inr .commit,.inr .recordWinner] t [] ∧
      t.1.1.winner = some true ∧ t.1.1.recipient.committedKeys = [0] := by
  let g := perform true credited .grant
  let p := perform false g (.dispatch 0)
  let c := perform false p .commit
  let wipe : State := (c.1,none)
  let retry := perform true wipe (.dispatch 0)
  let dedup := perform true retry .commit
  refine ⟨perform true dedup .recordWinner, ?_, rfl, rfl⟩
  exact .next rfl (acted false 0 start .grant) (.next rfl (acted true 0 credited .grant)
    (.next rfl (acted false 0 g (.dispatch 0)) (.next rfl (acted false 0 p .commit)
    (.next (t := wipe) rfl rfl (.next rfl (acted true 0 wipe (.dispatch 0))
    (.next rfl (acted true 0 retry .commit) (.next rfl (acted true 0 dedup .recordWinner) (.here _ _))))))))

theorem split_commit_refund_traps_credit :
    ObsPath (source 0) word [observation false .granted, observation false .dispatched,
        observation false .applied, none] start [.inl .grant,.inl (.dispatch 0),.inl .commit,.inl .refund] lost [] ∧
    lost.2 = none ∧ lost.1.1.c1Budget = 1 ∧ 0 ∈ lost.1.1.recipient.committedKeys ∧ total lost.1.1 = 2 ∧
    let reclaimed := perform false lost .refund
    (source 0).step lost (.inl .refund) (observation false .refunded) reclaimed ∧
      reclaimed.1.1.c1Budget = 0 ∧ perform false reclaimed .refund = reclaimed := by
  have path : ObsPath (source 0) word [observation false .granted, observation false .dispatched,
      observation false .applied, none] start [.inl .grant,.inl (.dispatch 0),.inl .commit,.inl .refund] lost [] :=
    .next rfl (acted false 0 start .grant) (.next rfl (acted false 0 credited (.dispatch 0))
      (.next rfl (acted false 0 pending .commit) (.next rfl rfl (.here _ _))))
  exact ⟨path,rfl,rfl,List.mem_cons_self,budget_conservation (path.toTerminalPath 4 (by decide)),
    acted false 0 lost .refund,rfl,rfl⟩

/-- Dispatch remains possible before join, but a post-fence retry reaches the
recipient guard and cannot apply even a fresh key. -/
theorem fenced_retry_rejected :
    ObsPath (source 0) word [observation false .fenced, observation false .dispatched, observation false .rejected]
      lost [.inl .installFence,.inl (.dispatch 1),.inl .commit] (perform false lost .installFence) [] := by
  let fenced := perform false lost .installFence
  exact .next rfl (acted false 0 lost .installFence) (.next rfl (acted false 0 fenced (.dispatch 1))
    (.next rfl (acted false 0 (perform false fenced (.dispatch 1)) .commit) (.here _ _)))

abbrev Routed := Option Reply ⊕ Option Reply

def route : Obs → Routed
  | none => .inl none
  | some (.inl o) => .inl (some o)
  | some (.inr o) => .inr (some o)

def pubNoQuery (_ : Routed) : Option Report := none
def pubQuiescent : Routed → Option Report
  | .inl (some (.joined d)) | .inr (some (.joined d)) => some d
  | _ => none

private def cutWord : List Command := [.grant,.dispatch 0,.commit,.installFence,.installFence,.joinAck]
private def cutPeer : Moore Command (Option Reply) (List Command) :=
  ⟨fun xs => xs.headD .joinAck, fun xs _ => xs.drop 1⟩
private def scheduler (guess : Option Report) : Moore (Action Bool Report) (Option Report) (Nat × Option Report) where
  move m := (m.2.or (if m.1 < cutWord.length then none else guess)).elim (.cont false) Action.stop
  update m o := (m.1+1,o)
private def projected (pub : Routed → Option Report) (guess : Option Report) :=
  (publicProjectedTermController pub cutPeer cutPeer (scheduler guess)).map id (fun _ => route)
private def initial := (cutWord, ([] : List Command), (0, (none : Option Report)))
private def outcome (b : Bool) : Report := if b then .committed else .notCommitted
private def cut (b : Bool) : State :=
  perform false ((if b then applied else pending).1,none) .installFence
private def joined (b : Bool) := perform false (cut b) .joinAck
private def cutHistory (b : Bool) : List Obs :=
  [observation false .granted, observation false .dispatched,
    observation false (if b then .applied else .waiting), none,
    observation false .fenced, observation false (.joined (outcome b))]

private theorem cut_path (reveal : Bool) (guess : Option Report) (b : Bool) :
    let ctl := projected (if reveal then pubQuiescent else pubNoQuery) guess
    ObsPath (source 0) ctl (cutHistory b) start initial (joined b) (ctl.run initial (cutHistory b)) := by
  cases reveal <;> cases b
  all_goals
    refine .next rfl (acted false 0 start .grant) (.next rfl (acted false 0 credited (.dispatch 0)) ?_)
    first | refine .next rfl (acted false 0 pending .commit) ?_ | refine .next rfl (waited false 0 pending .commit) ?_
    refine .next rfl rfl (.next rfl (acted false 0 _ .installFence) (.next rfl (acted false 0 _ .joinAck) (.here _ _)))

/-- Even with a hidden physical join (and fencing/idempotency held fixed),
always-`none` public evidence (`pubNoQuery`, no public recipient status) does
not distinguish crash-before-effect from crash-after-effect. Neither definite
report is justified. -/
theorem pubNoQuery_not_justified (guess : Option Report) (d : Report) :
    ¬ JustifiesStop (source 0) (projected pubNoQuery guess) (pubNoQuery ∘ route) start initial
      ((cutHistory true).map (pubNoQuery ∘ route)) d := by
  intro h
  cases d
  · have wrong := (h (joined false) ⟨cutHistory false,_,rfl,cut_path false guess false⟩).2.2.2
    nomatch wrong
  · have wrong := (h (joined true) ⟨cutHistory true,_,rfl,cut_path false guess true⟩).2.2.2
    nomatch wrong

theorem pubNoQuery_definite_stop_unsafe (d : Report) :
    ¬ TerminalSafe (source 0) (projected pubNoQuery (some d)) 6 start initial := by
  intro safe
  have j := (public_terminalSafe_iff_justified_at (source 0) route pubNoQuery cutPeer cutPeer
    (scheduler (some d)) 6 start initial).mp safe
  exact pubNoQuery_not_justified (some d) d (j.1 _ (by decide) d rfl)

private theorem joined_truth {k b a s t d}
    (edge : (source k).step s (command b a) (observation b (.joined d)) t) :
    (source k).terminal t d := by
  have localTruth (l u : Local) (mem : (Reply.joined d,u) ∈ (peerEnum b k).successors l a) :
      u.1.1.recipient.joined = true ∧ u.1.1.recipient.revoked = true ∧ u.1.2 = none ∧
        reportFor k u.1.1.recipient = d := by
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    have eq := List.mem_singleton.mp mem
    cases a with
    | joinAck =>
      simp only [act] at eq
      split at eq
      · rename_i h
        have hd : d = reportFor k l.1.1.recipient := Reply.joined.inj (congrArg Prod.fst eq)
        have ht := congrArg Prod.snd eq
        dsimp only at ht
        rw [ht, hd]
        exact ⟨rfl,h.1,rfl,rfl⟩
      · exact nomatch (congrArg Prod.fst eq)
    | _ =>
      simp only [act] at eq
      repeat' split at eq
      all_goals exact nomatch (congrArg Prod.fst eq)
  cases b <;> exact localTruth _ _ edge.1

private theorem final_quiescent_truth {k : Nat} {ctl : Moore (Action Cmd Report) Obs M}
    {xs s m t q d} (p : ObsPath (source k) ctl xs s m t q)
    (last : (xs.map (pubQuiescent ∘ route)).getLast? = some (some d)) :
    (source k).terminal t d := by
  induction p with
  | here => cases last
  | @next s' u z m' q' a o xs move edge tail ih =>
    cases xs with
    | cons x xs => exact ih last
    | nil =>
      cases tail
      cases o with
      | none => cases last
      | some o =>
        cases a <;> cases o
        · rename_i a o
          cases o <;> cases last
          exact joined_truth (b := false) edge
        · exact False.elim edge
        · exact False.elim edge
        · rename_i a o
          cases o <;> cases last
          exact joined_truth (b := true) edge

theorem pubQuiescent_justified {k : Nat} {ctl : Moore (Action Cmd Report) Obs M} {s m history d}
    (last : history.getLast? = some (some d)) :
    JustifiesStop (source k) ctl (pubQuiescent ∘ route) s m history d := by
  rintro t ⟨xs,q,eq,path⟩
  exact final_quiescent_truth path (eq ▸ last)

theorem split_stop_reachable_and_truthful (b : Bool) :
    let ctl := projected pubQuiescent none
    let q := ctl.run initial (cutHistory b)
    ObsPath (source 0) ctl (cutHistory b) start initial (joined b) q ∧
    ctl.move q = .stop (outcome b) ∧ (source 0).terminal (joined b) (outcome b) := by
  dsimp only
  have path := cut_path true none b
  have last : ((cutHistory b).map (pubQuiescent ∘ route)).getLast? = some (some (outcome b)) := by
    cases b <;> rfl
  exact ⟨path, by cases b <;> rfl, pubQuiescent_justified last _ ⟨_,_,rfl,path⟩⟩

private theorem scheduler_none_run_snd (m : Nat × Option Report) (xs : List (Option Report)) :
    ((scheduler none).run m xs).2 = match xs.getLast? with | none => m.2 | some o => o := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (m.1 + 1, x)

/-- The `pubQuiescent` projected policy is `TerminalSafe` at every finite
horizon `n`, by `public_terminalSafe_iff_justified_at` and `pubQuiescent_justified`. -/
theorem pubQuiescent_terminalSafe (n : Nat) :
    TerminalSafe (source 0) (projected pubQuiescent none) n start initial := by
  apply (public_terminalSafe_iff_justified_at (source 0) route pubQuiescent cutPeer cutPeer
    (scheduler none) n start initial).mpr
  refine ⟨?_, fun _ t _ _ _ _ _ => ⟨trivial, none, (t.1, none), rfl⟩⟩
  intro history _ d hstop
  have hlast : history.getLast? = some (some d) := by
    have hr := scheduler_none_run_snd initial.2.2 history
    have hite : (if ((scheduler none).run initial.2.2 history).1 < cutWord.length
        then (none : Option Report) else none) = none := by
      split <;> rfl
    change (((scheduler none).run initial.2.2 history).2.or
      (if ((scheduler none).run initial.2.2 history).1 < cutWord.length then none else none)).elim
        (.cont false) Action.stop = .stop d at hstop
    rw [hr, hite] at hstop
    cases hl : history.getLast? with
    | none => rw [hl] at hstop; cases hstop
    | some o =>
      rw [hl] at hstop
      cases o with
      | none => cases hstop
      | some d' => cases hstop; rfl
  exact pubQuiescent_justified hlast

namespace CompletionSlice

/-- Same protocol rows, routing the outer crash reply to the acting child.
The fixed policy polls an already-dispatched attempt at key 0. -/
def enumeration (b : Bool) : Enumeration Local Command (Option Reply) where
  successors s a := (none,((s.1.1,none),s.2)) ::
    ((peerEnum b 0).successors s a).map (fun (o,t) => (some o,t))
  permitted _ _ := true

def peer (b : Bool) : Source Local Command (Option Reply) where
  step s a o t := match o with
    | none => t = ((s.1.1,none),s.2)
    | some o => (SplitWinnerRefinement.peer b 0).step s a o t
  permitted _ _ := True

private theorem corresponds (b : Bool) : Corresponds (peer b) (enumeration b) := by
  refine ⟨?_, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩
  intro s a o t
  cases o <;> simp [peer, enumeration, SplitWinnerRefinement.peer, List.mem_map, eq_comm]

def routed (a : Cmd) (o : Obs) : Routed :=
  match a, o with
  | .inr _, none => .inr none
  | _, o => route o

theorem step_iff (s t : State) (a : Cmd) (o : Obs) :
    (sharedComposeSource (peer false) (peer true)).step (pack s) a (routed a o) (pack t) ↔
      (source 0).step s a o t := by
  rcases s with ⟨⟨l,x,y⟩,v⟩
  rcases t with ⟨⟨l',x',y'⟩,v'⟩
  cases a <;> cases o <;>
    simp [pack, routed, route, sharedComposeSource, peer, source, base, envCrashTermSource,
      envCrashSource, and_assoc, and_left_comm, and_comm]
  all_goals rename_i o; cases o <;> rfl

private def credits : Ledger := { parentBudget := 0, c1Budget := 1, c2Budget := 1 }
private def worlds : List Shared :=
  [[],[0]].flatMap fun keys => [none,some (false,0),some (true,0)].map fun v =>
    ({credits with recipient := {committedKeys := keys}},v)
private def rely (_ : Shared) := worlds
private def cert : List (Local × Unit) := worlds.flatMap fun g => [((g,false),()),((g,true),())]
def ctl : Moore Command (Option Reply) Unit := ⟨fun _ => .commit, fun _ _ => ()⟩
def supply : Option Reply → Bool
  | some .applied | some .deduplicated => true
  | _ => false
private def rank (p : Local × Unit) := if p.1.2 then 0 else 1

theorem local_checks (b : Bool) :
    certifyLocalSafe (enumeration b) ctl cert rely = true ∧
    certifyLocalObligation (enumeration b) ctl cert rely Prod.snd (fun _ _ o _ => supply o) rank = true ∧
    cert.all (fun (s,_) => ((enumeration b).successors s .commit).all fun (_,t) =>
      decide (t.1 ∈ worlds)) = true := by
  cases b <;> decide

private abbrev R (_ g' : Shared) := g' ∈ worlds
private theorem cover (g g' : Shared) (h : R g g') : g' ∈ rely g := h

private theorem safeCert (b : Bool) : LocalSafeCert (peer b) ctl (· ∈ cert) R R :=
  certifyLocalSafe_sound (corresponds b) (local_checks b).1 cover
    (fun g s m o g' s' h edge =>
      decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (local_checks b).2.2 ((g,s),m) h)
        (o,(g',s')) ((corresponds b).1 .. |>.mpr edge)))

private theorem obligation (b : Bool) :
    NonCircularLocalObligation (peer b) ctl (· ∈ cert) R (fun s => s.2 = true)
      (fun _ _ o _ => supply o = true) rank :=
  certifyLocalObligation_sound (corresponds b) (local_checks b).2.1 cover
    (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)

def inFlight (b : Bool) : State := ((credits,false,false),some (b,0))

theorem left_completion_bound (sched : Moore (Action Bool Report) P M) (pub : Routed → P) {m t q} :
    ¬ SupplyPath (sharedComposeTermSource (peer false) (peer true) (fun s => truth 0 (unpack s)))
      (publicProjectedTermController pub ctl ctl sched) (leftSupply (fun _ _ o _ => supply o = true))
      (fun s => s.2.1 ≠ true) 1 (pack (inFlight false)) ((),(),m) t q :=
  compositional_obligation_sound (safeCert false) (safeCert true) (obligation false) pub sched _
    (by change (((pack (inFlight false)).1,false),()) ∈ cert; decide)
    (by change (((pack (inFlight false)).1,false),()) ∈ cert; decide) (Nat.le_refl 1)

/-- The slice includes supplied edges for either possible owner, not just
unsupplied crash or deferral edges. These are also actual split-source edges. -/
theorem completion_available (b : Bool) :
    (source 0).step (inFlight b) (command b .commit) (observation b .applied)
      (perform b (inFlight b) .commit) ∧ supply (some .applied) = true := by
  cases b
  · exact ⟨acted false 0 (inFlight false) .commit,rfl⟩
  · exact ⟨acted true 0 (inFlight true) .commit,rfl⟩

theorem credited_attempt_reachable (b : Bool) :
    ObsPath (source 0) word [observation false .granted, observation true .granted, observation b .dispatched]
      start [.inl .grant,.inr .grant,command b (.dispatch 0)] (inFlight b) [] := by
  let granted := perform true credited .grant
  refine .next rfl (acted false 0 start .grant) (.next rfl (acted true 0 credited .grant) ?_)
  cases b
  · exact .next rfl (acted false 0 granted (.dispatch 0)) (.here _ _)
  · exact .next rfl (acted true 0 granted (.dispatch 0)) (.here _ _)

end CompletionSlice

end SourceOracle.SplitWinnerRefinement
