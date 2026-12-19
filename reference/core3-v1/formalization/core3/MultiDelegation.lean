import CompositionalCert
import RemoteDelegation

namespace SourceOracle.MultiDelegation
open Core3 (Moore)
open RemoteDelegation (Recipient remoteCommit fenced_rejects)

structure Dur where
  parentBudget : Nat := 2
  c1Budget : Nat := 0
  c2Budget : Nat := 0
  recipient : Recipient := {}
  winner : Option Bool := none
  deriving DecidableEq

abbrev State := Dur × Option Bool

def start : State := ({}, none)

def total (d : Dur) := d.parentBudget + d.c1Budget + d.c2Budget

def held (b : Bool) (d : Dur) := if b then d.c2Budget else d.c1Budget

private def put (b : Bool) (d : Dur) (n : Nat) : Dur :=
  if b then { d with c2Budget := n } else { d with c1Budget := n }

private def grant (b : Bool) (d : Dur) : Bool × Dur :=
  match d.parentBudget with
  | 0 => (false, d)
  | n+1 => (true, put b { d with parentBudget := n } (held b d + 1))

-- A successful spend releases the child's reserved unit to the parent.
private def refund (b : Bool) (d : Dur) : Bool × Dur :=
  match held b d with
  | 0 => (false, d)
  | n+1 => (true, put b { d with parentBudget := d.parentBudget + 1 } n)

private theorem total_put (b : Bool) (d : Dur) (p n : Nat) :
    total (put b { d with parentBudget := p } n) = p + n + held (!b) d := by
  cases b <;> simp [total, put, held, Nat.add_comm, Nat.add_left_comm]

private theorem total_held (b : Bool) (d : Dur) :
    total d = d.parentBudget + held b d + held (!b) d := by
  cases b <;> simp [total, held, Nat.add_comm, Nat.add_left_comm]

private theorem grant_total (b : Bool) (d : Dur) : total (grant b d).2 = total d := by
  unfold grant
  split
  · rfl
  · rename_i n h
    simp only [total_put, total_held b d, h, Nat.add_succ, Nat.succ_add]

private theorem refund_total (b : Bool) (d : Dur) : total (refund b d).2 = total d := by
  unfold refund
  split
  · rfl
  · rename_i n h
    simp only [total_put, total_held b d, h, Nat.add_succ, Nat.succ_add]

inductive ParentCmd where | grant1 | refund1 | grant2 | refund2 | revoke | join
  deriving DecidableEq
inductive ParentReply where | waiting | granted1 | granted2 | refunded | revoked | joined (b : Bool)
  deriving DecidableEq
inductive ChildReply where | waiting | rejected | won
  deriving DecidableEq

private def parentRow (d : Dur) : ParentCmd → ParentReply × Dur
  | .grant1 => let (ok,t) := grant false d; (if ok then .granted1 else .waiting, t)
  | .grant2 => let (ok,t) := grant true d; (if ok then .granted2 else .waiting, t)
  | .refund1 => let (ok,t) := refund false d; (if ok then .refunded else .waiting, t)
  | .refund2 => let (ok,t) := refund true d; (if ok then .refunded else .waiting, t)
  | .revoke => (.revoked, {d with recipient := {d.recipient with revoked := true}})
  | .join => (d.winner.elim .waiting .joined, d)

private def attempt (k : Nat) (b : Bool) (d : Dur) : ChildReply × Dur :=
  if held b d = 0 then (.rejected, d) else
  match remoteCommit true true d.recipient k with
  | none => (.rejected, d)
  | some r => (.won, { (refund b d).2 with recipient := {r with revoked := true}, winner := some b })

private def childRows (k : Nat) (b : Bool) (d : Dur) (poll : Bool) : List (ChildReply × Dur) :=
  (.waiting, d) :: if poll then [attempt k b d] else []

private def child (k : Nat) (b : Bool) : Source (Dur × Unit) Bool ChildReply where
  step s a o t := (o,t.1) ∈ childRows k b s.1 a
  permitted _ _ := True

private def childEnum (k : Nat) (b : Bool) : Enumeration (Dur × Unit) Bool ChildReply where
  successors s a := (childRows k b s.1 a).map fun (o,d) => (o,d,())
  permitted _ _ := true

private theorem child_corresponds (k : Nat) (b : Bool) : Corresponds (child k b) (childEnum k b) := by
  refine ⟨?_, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩
  rintro ⟨s, ⟨⟩⟩ a o ⟨t, ⟨⟩⟩
  simp [child, childEnum, List.mem_map]

private def children (k : Nat) := sharedComposeSource (child k false) (child k true)
abbrev Cmd := ParentCmd ⊕ (Bool ⊕ Bool)
abbrev Reply := ParentReply ⊕ (ChildReply ⊕ ChildReply)
abbrev Routed := Option ParentReply ⊕ (ChildReply ⊕ ChildReply)

private def childVol (old : Option Bool) : ChildReply ⊕ ChildReply → Option Bool
  | .inl .won => some false
  | .inr .won => some true
  | _ => old

private def base (k : Nat) : TermSource State Cmd Reply Bool where
  step s a o t := match a, o with
    | .inl a, .inl o => (o,t.1) = parentRow s.1 a ∧ t.2 = s.2
    | .inr a, .inr o => (children k).step (s.1,(),()) a o (t.1,(),()) ∧ t.2 = childVol s.2 o
    | _, _ => False
  permitted _ _ := True
  terminal s b := s.1.winner = some b ∧ s.1.recipient.revoked = true ∧ k ∈ s.1.recipient.committedKeys

def source (k : Nat) := envCrashTermSource (base k) none

private theorem parent_total (d : Dur) (a : ParentCmd) : total (parentRow d a).2 = total d := by
  cases a
  · exact grant_total false d
  · exact refund_total false d
  · exact grant_total true d
  · exact refund_total true d
  · rfl
  · rfl

private theorem attempt_total (k : Nat) (b : Bool) (d : Dur) : total (attempt k b d).2 = total d := by
  unfold attempt
  split
  · rfl
  · split
    · rfl
    · exact refund_total b d

private theorem child_step_iff {k : Nat} {a : Bool ⊕ Bool} {o : ChildReply ⊕ ChildReply} {d t : Dur} :
    (children k).step (d,(),()) a o (t,(),()) ↔ match a, o with
    | .inl a, .inl o => (o,t) ∈ childRows k false d a
    | .inr a, .inr o => (o,t) ∈ childRows k true d a
    | _, _ => False := by
  cases a <;> cases o <;> simp [children, sharedComposeSource, child]

private theorem rows_effect {k : Nat} {b a : Bool} {d t : Dur} {o : ChildReply} {I : Dur → Prop}
    (mem : (o,t) ∈ childRows k b d a) (same : I d) (work : I (attempt k b d).2) : I t := by
  cases a <;> simp [childRows] at mem
  · exact mem.2 ▸ same
  · rcases mem with eq | eq
    · exact eq.2 ▸ same
    · have he : t = (attempt k b d).2 := congrArg Prod.snd eq
      rwa [he]

private theorem durable_path {k : Nat} {ctl : Moore (Action Cmd Bool) (Option Reply) M}
    {I : Dur → Prop} (parent : ∀ d a, I d → I (parentRow d a).2)
    (work : ∀ d b, I d → I (attempt k b d).2) {n s m t q}
    (path : TerminalPath (source k) ctl n s m t q) (init : I s.1) : I t.1 := by
  apply envCrash_durable_invariant_terminalPath (src := base k) none ?_ path init
  intro s a o t edge inv
  cases a <;> cases o
  · have eq : t.1 = (parentRow s.1 _).2 := congrArg Prod.snd edge.1
    rw [eq]
    exact parent _ _ inv
  · exact False.elim edge
  · exact False.elim edge
  · have localStep := child_step_iff.mp edge.1
    rename_i a o
    cases a <;> cases o
    · exact rows_effect localStep inv (work _ _ inv)
    · exact False.elim localStep
    · exact False.elim localStep
    · exact rows_effect localStep inv (work _ _ inv)

theorem budget_conservation {k : Nat} {ctl : Moore (Action Cmd Bool) (Option Reply) M}
    {n m t q} (path : TerminalPath (source k) ctl n start m t q) : total t.1 = 2 :=
  durable_path (fun d a h => (parent_total d a).trans h)
    (fun d b h => (attempt_total k b d).trans h) path rfl

private def wonReply (b : Bool) : Option Reply := some (.inr (if b then .inr .won else .inl .won))

theorem spend_requires_budget {k : Nat} {s t : State} {a : Cmd} {b : Bool}
    (edge : (source k).step s a (wonReply b) t) : 0 < held b s.1 := by
  cases a with
  | inl _ => cases b <;> exact False.elim edge
  | inr a =>
    have mem := child_step_iff.mp edge.1
    have need {b' poll : Bool} (mem : (ChildReply.won,t.1) ∈ childRows k b' s.1 poll) :
        0 < held b' s.1 := by
      apply Nat.pos_of_ne_zero
      intro empty
      cases poll <;> simp [childRows, attempt, empty] at mem
    cases b <;> cases a <;> first | exact need mem | exact False.elim mem

private def finished (k : Nat) : Recipient := {revoked := true, committedKeys := [k]}

private def outcome (k : Nat) (d : Dur) : Prop :=
  d.recipient = match d.winner with
    | none => { revoked := d.recipient.revoked }
    | some _ => finished k

private theorem attempt_outcome (k : Nat) (b : Bool) (d : Dur) (h : outcome k d) :
    outcome k (attempt k b d).2 := by
  unfold attempt
  split
  · exact h
  · cases hw : d.winner with
    | some w =>
      have hr : d.recipient = finished k := by simpa [outcome, hw] using h
      rw [fenced_rejects _ _ (by rw [hr]; rfl) true]
      exact h
    | none =>
      have hr : d.recipient = {revoked := d.recipient.revoked} := by simpa [outcome, hw] using h
      cases hf : d.recipient.revoked
      · rw [show d.recipient = {} from hr.trans (by rw [hf])]
        simp [remoteCommit, outcome, finished]
      · rw [fenced_rejects _ _ hf true]
        exact h

private theorem parent_outcome (k : Nat) (d : Dur) (a : ParentCmd) (h : outcome k d) :
    outcome k (parentRow d a).2 := by
  cases a
  · cases hp : d.parentBudget <;> simpa [outcome, parentRow, grant, put, hp] using h
  · cases hp : held false d <;> simpa [outcome, parentRow, refund, put, hp] using h
  · cases hp : d.parentBudget <;> simpa [outcome, parentRow, grant, put, hp] using h
  · cases hp : held true d <;> simpa [outcome, parentRow, refund, put, hp] using h
  · cases hw : d.winner <;> simp only [outcome, parentRow, hw] at h ⊢
    · rw [h]
    · rw [h]
      rfl
  · exact h

theorem first_result_wins_at_most_once (k : Nat) {ctl : Moore (Action Cmd Bool) (Option Reply) M}
    {n m t q} (path : TerminalPath (source k) ctl n start m t q) :
    t.1.recipient.committedKeys.count k ≤ 1 ∧ t.1.recipient.orphan = false ∧ t.1.recipient.dup = false := by
  have h := durable_path (parent_outcome k) (fun d b => attempt_outcome k b d) path (I := outcome k) rfl
  cases hw : t.1.winner <;> simp only [outcome, hw] at h <;> rw [h] <;>
    simp [finished]

theorem loser_fenced (k : Nat) (b : Bool) (d : Dur) (fence : d.recipient.revoked = true) :
    attempt k b d = (.rejected, d) := by
  unfold attempt
  rw [fenced_rejects _ _ fence true]
  split <;> rfl

/-- After a winning result installs the fence, no continuation can replace it,
including continuations with parent commands and environment crashes. -/
theorem fenced_winner_persists {k : Nat} {ctl : Moore (Action Cmd Bool) (Option Reply) M}
    {n s m t q b} (path : TerminalPath (source k) ctl n s m t q)
    (fence : s.1.recipient.revoked = true) (winner : s.1.winner = some b) :
    t.1.recipient.revoked = true ∧ t.1.winner = some b := by
  refine durable_path (I := fun d => d.recipient.revoked = true ∧ d.winner = some b) ?_ ?_ path
    ⟨fence,winner⟩
  · intro d a h
    cases a
    · cases hp : d.parentBudget <;> simpa [parentRow, grant, put, hp] using h
    · cases hp : held false d <;> simpa [parentRow, refund, put, hp] using h
    · cases hp : d.parentBudget <;> simpa [parentRow, grant, put, hp] using h
    · cases hp : held true d <;> simpa [parentRow, refund, put, hp] using h
    · exact ⟨rfl,h.2⟩
    · exact h
  · intro d b' h
    rw [loser_fenced k b' d h.1]
    exact h

private def childCtl : Moore Bool ChildReply Bool :=
  ⟨fun done => !done, fun done o => match o with | .won => true | _ => done⟩

private def turns : Moore Bool Unit Bool := ⟨id, fun b _ => !b⟩
private def childController := publicProjectedController (fun _ => ()) childCtl childCtl turns

private def commands : List ParentCmd := [.grant1,.refund1,.grant2,.refund2,.revoke,.join]
private def rely (k : Nat) (d : Dur) : List Dur :=
  (commands.map fun a => (parentRow d a).2) ++ [d, (attempt k false d).2, (attempt k true d).2]
private def Guar (k : Nat) (d t : Dur) : Prop := t ∈ rely k d

private theorem parent_guar (k : Nat) (d : Dur) (a : ParentCmd) : Guar k d (parentRow d a).2 :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a, by cases a <;> decide, rfl⟩)

private theorem child_guar {k : Nat} {b a : Bool} {d t : Dur} {o : ChildReply}
    (edge : (child k b).step (d,()) a o (t,())) : Guar k d t :=
  rows_effect edge (List.mem_append_right _ (by simp))
    (List.mem_append_right _ (by cases b <;> simp))

private def worlds : List Dur :=
  [(2,0,0), (1,1,0), (1,0,1), (0,2,0), (0,1,1), (0,0,2)].flatMap fun (p,a,b) =>
    [(({} : Recipient),none), ({revoked := true},none), (finished 0,some false), (finished 0,some true)].map
      fun (r,w) => ⟨p,a,b,r,w⟩

private def cert : List ((Dur × Unit) × Bool) :=
  worlds.flatMap fun d => [((d,()),false), ((d,()),true)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem local_certificates :
    certifyLocalSafe (childEnum 0 false) childCtl cert (rely 0) = true ∧
    certifyLocalSafe (childEnum 0 true) childCtl cert (rely 0) = true := by decide

private def certified (d : Dur × Unit × Unit) (m : Bool × Bool × Bool) : Prop :=
  ((d.1,()),m.1) ∈ cert ∧ ((d.1,()),m.2.1) ∈ cert

private theorem localCertificate (b : Bool) : LocalSafeCert (child 0 b) childCtl (· ∈ cert) (Guar 0) (Guar 0) :=
  certifyLocalSafe_sound (child_corresponds 0 b) (by cases b; exact local_certificates.1; exact local_certificates.2)
    (fun _ _ h => h) (by rintro g ⟨⟩ m o g' ⟨⟩ _ edge; exact child_guar edge)

inductive Phase where | grant | play | drain | join | done (b : Bool)
  deriving DecidableEq

private def parentCtl : Moore ParentCmd (Option ParentReply) ParentCmd where
  move := id
  update p o := match o with
    | some .granted1 => .grant2
    | some .granted2 => .join
    | _ => p

private def scheduler : Moore (Action Bool Bool) Routed Phase where
  move
    | .grant | .join => .cont false
    | .play | .drain => .cont true
    | .done b => .stop b
  update p o := match p, o with
    | _, .inl (some (.joined b)) => .done b
    | .grant, .inl (some .granted2) => .play
    | .play, .inr (.inl .won) | .play, .inr (.inr .won) => .drain
    | .drain, .inr _ => .join
    | _, _ => p

private def route : Option Reply → Routed
  | none => .inl none
  | some (.inl o) => .inl (some o)
  | some (.inr o) => .inr o

abbrev Mode := ParentCmd × (Bool × Bool × Bool) × Phase

def controller : Moore (Action Cmd Bool) (Option Reply) Mode :=
  (publicProjectedTermController id parentCtl childController scheduler).map id (fun _ => route)

def initialMode : Mode := (.grant1, (false,false,false), .grant)

private theorem joined_truth {k : Nat} {s t : State} {a : Cmd} {b : Bool}
    (h : outcome k s.1) (edge : (source k).step s a (some (.inl (.joined b))) t) :
    (source k).terminal t b := by
  cases a with
  | inr _ => exact False.elim edge
  | inl a =>
    have eq : (.joined b,t.1) = parentRow s.1 a := edge.1
    cases a <;> simp [parentRow] at eq
    all_goals try (split at eq <;> exact nomatch eq.1)
    case join =>
      cases hw : s.1.winner <;> simp [hw] at eq
      obtain ⟨rfl,ht⟩ := eq
      have hr : s.1.recipient = finished k := by simpa [outcome, hw] using h
      exact ⟨ht.symm ▸ hw, by rw [ht, hr]; rfl, by rw [ht, hr]; exact List.mem_cons_self⟩

private theorem child_ready {s : State} {m : Bool × Bool × Bool}
    (h : certified (s.1,(),()) m) : Ready (source 0).toSource s (.inr (childController.move m)) := by
  have localReady := (compositional_safety_sound (localCertificate false) (localCertificate true)
    (fun _ => ()) turns (s := (s.1,(),())) (m := m) h.1 h.2 0) _ _ (.here 0 _ _)
  obtain ⟨_,o,t,edge⟩ := localReady
  obtain ⟨d,⟨⟩,⟨⟩⟩ := t
  exact ⟨trivial, some (.inr o), (d,childVol s.2 o), edge,rfl⟩

private theorem terminal_invariant {n t q} (path : TerminalPath (source 0) controller n start initialMode t q) :
    certified (t.1,(),()) q.2.1 ∧ ∀ b, q.2.2 = .done b → (source 0).terminal t b := by
  have follow {n s m t q} (path : TerminalPath (source 0) controller n s m t q)
      (certs : certified (s.1,(),()) m.2.1) (clean : outcome 0 s.1)
      (truth : ∀ b, m.2.2 = .done b → (source 0).terminal s b) :
      certified (t.1,(),()) q.2.1 ∧ ∀ b, q.2.2 = .done b → (source 0).terminal t b := by
    induction path with
    | here => exact ⟨certs, truth⟩
    | @next n s x t m q a o move edge rest ih =>
      have clean' : outcome 0 x.1 := durable_path (parent_outcome 0) (fun d b => attempt_outcome 0 b d)
        (.next move edge (.here 0 _ _)) clean
      apply ih ?_ clean' ?_
      · cases o with
        | none =>
          have hx : x = (s.1,none) := edge
          subst x
          exact certs
        | some o =>
          cases a with
          | inl a =>
            cases o with
            | inr _ => exact False.elim edge
            | inl o =>
              have h : x.1 = (parentRow s.1 a).2 := congrArg Prod.snd edge.1
              have guar : Guar 0 s.1 x.1 := by rw [h]; exact parent_guar 0 s.1 a
              exact ⟨(localCertificate false).stable _ _ _ _ certs.1 guar,
                (localCertificate true).stable _ _ _ _ certs.2 guar⟩
          | inr a =>
            cases o with
            | inl _ => exact False.elim edge
            | inr o =>
              have select : a = childController.move m.2.1 := by
                cases hp : m.2.2 <;> simp [controller, Moore.map, publicProjectedTermController, scheduler, hp] at move
                all_goals exact move.symm
              subst a
              exact compositional_cert_step (localCertificate false) (localCertificate true)
                (fun _ => ()) turns certs.1 certs.2 edge.1
      · intro b stop
        have tick : (controller.update m o).2.2 = scheduler.update m.2.2 (route o) := by
          change ((publicProjectedTermController id parentCtl childController scheduler).update m (route o)).2.2 = _
          generalize route o = p
          cases p <;> rfl
        rw [tick] at stop
        have active : ∀ w, m.2.2 ≠ .done w := by
          intro w hp
          simp [controller, Moore.map, publicProjectedTermController, scheduler, hp] at move
        have observed : o = some (.inl (.joined b)) := by
          generalize m.2.2 = p at active stop
          cases p
          case done w => exact (active w rfl).elim
          all_goals
            cases o with
            | none => simp [route, scheduler] at stop
            | some reply =>
              cases reply with
              | inl reply =>
                cases reply <;> simp [route, scheduler] at stop ⊢
                all_goals exact stop
              | inr reply =>
                cases reply with
                | inl r | inr r => cases r <;> simp [route, scheduler] at stop
        rw [observed] at edge
        exact joined_truth clean edge
  exact follow path ⟨by decide, by decide⟩ rfl (by intro b h; cases h)

theorem terminal_safe (n : Nat) : TerminalSafe (source 0) controller n start initialMode := by
  intro t q path
  obtain ⟨certs, truth⟩ := terminal_invariant path
  have parentReady : Ready (source 0).toSource t (.inl (parentCtl.move q.1)) :=
    ⟨trivial, some (.inl (parentRow t.1 (parentCtl.move q.1)).1),
      ((parentRow t.1 (parentCtl.move q.1)).2, t.2), rfl, rfl⟩
  cases hp : q.2.2
  all_goals simp only [controller, Moore.map, publicProjectedTermController, scheduler, hp, id_eq]
  case grant => exact parentReady
  case play => exact child_ready certs
  case drain => exact child_ready certs
  case join => exact parentReady
  case done b => exact truth b hp

private def after1 : State := ((grant false start.1).2, none)
private def after2 : State := ((grant true after1.1).2, none)
private def winnerState (b : Bool) : State := ((attempt 0 b after2.1).2, some b)

/-- Both children hold one credit. Whoever wins, the other child polls the
same key before join and is rejected by the already-installed recipient fence. -/
theorem multi_stop_reachable_and_truthful (b : Bool) :
    (∀ n, TerminalSafe (source 0) controller n start initialMode) ∧
    ∃ t q, TerminalPath (source 0) controller 6 start initialMode t q ∧
      controller.move q = .stop b ∧ (source 0).terminal t b := by
  refine ⟨terminal_safe, ?_⟩
  have grants {z q} (tail : TerminalPath (source 0) controller 4 after2
      (.join, (false,false,false), .play) z q) : TerminalPath (source 0) controller 6 start initialMode z q :=
    .next (t := after1) (o := some (.inl .granted1)) rfl ⟨rfl,rfl⟩
      (.next (t := after2) (o := some (.inl .granted2)) rfl ⟨rfl,rfl⟩ tail)
  cases b
  · let reset : State := ((winnerState false).1, none)
    refine ⟨reset, (.join,(true,false,false),.done false), grants ?_, rfl, ⟨rfl,rfl,List.mem_cons_self⟩⟩
    refine .next (t := winnerState false) (o := wonReply false) rfl
      ⟨⟨List.Mem.tail _ List.mem_cons_self,rfl⟩,rfl⟩ ?_
    refine .next (t := reset) (o := none) rfl rfl ?_
    refine .next (t := reset) (o := some (.inr (.inr .rejected))) rfl
      ⟨⟨List.Mem.tail _ List.mem_cons_self,rfl⟩,rfl⟩ ?_
    exact .next (o := some (.inl (.joined false))) rfl ⟨rfl,rfl⟩ (.here 0 _ _)
  · refine ⟨winnerState true, (.join,(false,true,true),.done true), grants ?_, rfl, ⟨rfl,rfl,List.mem_cons_self⟩⟩
    refine .next (t := after2) (o := some (.inr (.inl .waiting))) rfl ⟨⟨List.mem_cons_self,rfl⟩,rfl⟩ ?_
    refine .next (t := winnerState true) (o := wonReply true) rfl ⟨⟨List.Mem.tail _ List.mem_cons_self,rfl⟩,rfl⟩ ?_
    refine .next (t := winnerState true) (o := some (.inr (.inl .rejected))) rfl
      ⟨⟨List.Mem.tail _ List.mem_cons_self,rfl⟩,rfl⟩ ?_
    exact .next (o := some (.inl (.joined true))) rfl ⟨rfl,rfl⟩ (.here 0 _ _)

end SourceOracle.MultiDelegation
