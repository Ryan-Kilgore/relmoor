import Core3FindingValue
import DurableLoss

namespace Core3FindingM2
open Core3 (Moore)
open SourceOracle (Action Ready TerminalPath TerminalSafe)
open SourceOracle.DurableLoss

private def initialPlant : State := {}

-- The transition proof fixes both the endpoint and the reply. Data comes from
-- the instantiated source constructors, not a second Lean transition table.
private structure Trace (atomic : Bool) (start : State) where
  state : State
  history : List Public
  run : Run atomic start history state

private theorem snoc {atomic : Bool} {s t : State} {h : List Public}
    (p : Run atomic s h t) :
    ∀ {e : Event} {o : Public} {u : State}, Env atomic t e o u → Run atomic s (h ++ [o]) u := by
  induction p with
  | here =>
    intro e o u edge
    exact .next edge .here
  | next first _ ih =>
    intro e o u edge
    exact .next first (ih edge)

private def starting (atomic : Bool) (s : State) : Trace atomic s := ⟨s, [], .here⟩

private def Trace.via (p : Trace atomic s) {e : Event} {o : Public} {t : State}
    (edge : Env atomic p.state e o t) : Trace atomic s :=
  ⟨t, p.history ++ [o], snoc p.run edge⟩

private def quiet (atomic : Bool) : Bool → Trace atomic initialPlant
  | false => (starting atomic initialPlant).via .idle
  | true => (starting atomic initialPlant).via (.commit rfl rfl rfl)

private def fenced (b : Bool) : Trace true initialPlant := (quiet true b).via .fence
private def drained (b : Bool) : Trace true initialPlant := (fenced b).via (.drain rfl)
private def joined (b : Bool) : Trace true initialPlant := (drained b).via (.join rfl rfl)

private def fencedSuffix (b : Bool) : Trace true (fenced b).state :=
  ((starting true (fenced b).state).via (.drain rfl)).via (.join rfl rfl)

private def lostCut : Trace true initialPlant := (starting true initialPlant).via (.loss rfl)

private def lostWorld : Bool → Trace true initialPlant
  | false => lostCut.via .idle
  | true => lostCut.via (.commit rfl rfl rfl)

private def closedJournal (p : Trace atomic initialPlant) (original : p.state.replacement = false) :
    Trace atomic initialPlant :=
  (((p.via .fence).via (.drain rfl)).via (.replace original)).via (.inspect rfl)

private def absentAtomic := closedJournal (starting true initialPlant) rfl
private def presentAtomic := closedJournal (quiet true true) rfl
private def absentAtomicAfterQuiet := closedJournal (quiet true false) rfl
private def absentSplit (b : Bool) : Trace false initialPlant :=
  match b with
  | false => closedJournal (quiet false false) rfl
  | true => closedJournal (quiet false true) rfl
private def presentSplit := closedJournal ((quiet false true).via (.append rfl rfl)) rfl

private def gap (b : Bool) : Trace true initialPlant :=
  match b with
  | false => ((drained false).via (.truncate rfl)).via (.inspect rfl)
  | true => ((drained true).via (.truncate rfl)).via (.inspect rfl)

private def liveReplacement : Trace true initialPlant := (starting true initialPlant).via (.replace rfl)
private def openJournal : Bool → Trace true initialPlant
  | false => (liveReplacement.via .idle).via (.inspect rfl)
  | true => (liveReplacement.via (.commit rfl rfl rfl)).via (.inspect rfl)
private def lateDrain (p : Trace true initialPlant) (replaced : p.state.replacement = true) :
    Trace true initialPlant :=
  ((p.via .fence).via (.drain rfl)).via (.inspect replaced)

private def receiptCut (b : Bool) : Trace true initialPlant :=
  match b with
  | false => (drained false).via (.replace rfl)
  | true => (drained true).via (.replace rfl)

private def retiredReceipt : Trace true initialPlant :=
  (receiptCut true).via (.oldReceipt rfl rfl rfl)
private def currentReceipt : Bool → Trace true initialPlant
  | false => (receiptCut false).via (.currentReceipt rfl rfl)
  | true => (receiptCut true).via (.currentReceipt rfl rfl)

-- Prop-valued source APIs are reflected only at the tested boundary.
private def truthBit (s : State) : Report → Bool
  | .notCommitted => decide (s.committed = false)
  | .committed => decide (s.committed = true)
  | .discharged => decide (s.pending = false)

private theorem truthBit_exact (s : State) (r : Report) :
    truthBit s r = true ↔ truth s r := by
  cases r <;> exact decide_eq_true_iff

private def canJoin (s : State) : Bool := decide (s.fenced = true ∧ s.live = false)
private theorem canJoin_exact {atomic : Bool} (s : State) :
    canJoin s = true ↔ ∃ o t, Env atomic s .join o t := by
  constructor
  · intro available
    have h : s.fenced = true ∧ s.live = false := of_decide_eq_true available
    exact ⟨_, _, .join h.1 h.2⟩
  · rintro ⟨o, t, edge⟩
    cases edge with
    | join f q => exact decide_eq_true ⟨f, q⟩

private def canCommit (s : State) : Bool :=
  decide (s.live = true ∧ s.fenced = false ∧ s.committed = false)
private theorem canCommit_exact {atomic : Bool} (s : State) :
    canCommit s = true ↔ ∃ o t, Env atomic s .commit o t := by
  constructor
  · intro available
    have h : s.live = true ∧ s.fenced = false ∧ s.committed = false := of_decide_eq_true available
    exact ⟨_, _, .commit h.1 h.2.1 h.2.2⟩
  · rintro ⟨o, t, edge⟩
    cases edge with
    | commit l f c => exact decide_eq_true ⟨l, f, c⟩

private def replacementInput (s : State) : List Bool :=
  [s.replacement, s.journalIdentity, s.covered, s.record, s.localMemo, s.liveAtCut]

private def lossInit (_ : List Public) (replacement identity covered record memo liveAtCut : Bool) : Bool :=
  replacement && !identity && !covered && !record && !memo && liveAtCut
private def lossMode (p : Trace true initialPlant) : Bool :=
  let s := p.state
  lossInit p.history s.replacement s.journalIdentity s.covered s.record s.localMemo s.liveAtCut
private def lossReport (m : Bool) : Report := if m then .notCommitted else .committed
private def lossPolicy : Moore (Action Cmd Report) Reply Bool where
  move m := .stop (lossReport m)
  update m _ := m

private def lossZero (p : Trace true initialPlant) : Bool := truthBit p.state (lossReport (lossMode p))
private theorem lossZero_exact (p : Trace true initialPlant) :
    lossZero p = true ↔ TerminalSafe commandSource lossPolicy 0 p.state (lossMode p) := by
  change truthBit p.state (lossReport (lossMode p)) = true ↔ _
  rw [truthBit_exact]
  constructor
  · intro yes _ _ pth
    cases pth
    exact yes
  · intro safe
    exact safe _ _ (.here ..)

private theorem loss_paths :
    Run true initialPlant [.cut] lostCut.state ∧
    Run true initialPlant [.cut, .quiet] (lostWorld false).state ∧
    Run true initialPlant [.cut, .quiet] (lostWorld true).state ∧
    replacementInput (lostWorld false).state = replacementInput (lostWorld true).state ∧
    ¬ Justifies true [.cut, .quiet] .notCommitted := by
  obtain ⟨cut, _, _, _, no, yes, refutes⟩ := live_after_durable_loss
  exact ⟨cut, no, yes, rfl, refutes⟩

private theorem loss_unsafe :
    ¬ (∀ t, Run true initialPlant [.cut, .quiet] t → TerminalSafe commandSource lossPolicy 0 t
      (lossInit [.cut, .quiet] t.replacement t.journalIdentity t.covered t.record t.localMemo t.liveAtCut)) :=
  no_safe_negative_at_loss lossPolicy lossInit rfl

private theorem fence_negative_refuted : ¬ Justifies true (fenced false).history .notCommitted :=
  fence_alone_countermodel.1

private theorem drain_negative_refuted : ¬ Justifies true (drained false).history .notCommitted :=
  fence_drain_examples.2.2.2.2

private theorem fence_and_drain_words :
    (fenced false).history = [.quiet, .fenced] ∧ (fenced true).history = (fenced false).history ∧
    (drained false).history = [.quiet, .fenced, .drained] ∧ (drained true).history = (drained false).history ∧
    (drained false).state.live = false ∧ (drained true).state.live = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fence_future {b : Bool} {h : List Public} {t : State}
    (path : Run true (fenced b).state h t) : t.committed = (fenced b).state.committed :=
  fenced_effect_stable path rfl

private theorem fenced_suffix_preserves (b : Bool) :
    (fencedSuffix b).state.committed = (fenced b).state.committed :=
  fence_future (b := b) (fencedSuffix b).run

private theorem joined_negative_sound : Justifies true (joined false).history .notCommitted :=
  authoritative_negative_join rfl

private theorem atomic_negative_sound : Justifies true absentAtomic.history .notCommitted :=
  atomic_journal_witness.2

private theorem atomic_prior_record :
    presentAtomic.history.getLast? = some (.journal true true true true) ∧
    presentAtomic.state.committed = true ∧ presentAtomic.state.record = true :=
  ⟨rfl, rfl, rfl⟩

private theorem gap_negative_refuted : ¬ Justifies true (gap true).history .notCommitted :=
  gap_countermodel

private theorem live_negative_refuted : ¬ Justifies true (openJournal true).history .notCommitted :=
  equal_attestations_live_countermodel.2.2.2.2

private theorem continuity_pairs :
    (gap false).history = (gap true).history ∧ (gap true).state.committed = true ∧
    (openJournal false).history = (openJournal true).history ∧
    attest (openJournal false).state = attest (openJournal true).state ∧
    (openJournal false).state.committed ≠ (openJournal true).state.committed :=
  ⟨rfl, rfl, rfl, rfl, Bool.false_ne_true⟩

private theorem late_drain_keeps_cut (b : Bool) :
    (lateDrain (openJournal b) (by cases b <;> rfl)).state.liveAtCut = (openJournal b).state.liveAtCut :=
  rfl

private theorem split_vs_atomic :
    (absentSplit true).history = absentAtomicAfterQuiet.history ∧
    ¬ Justifies false (absentSplit true).history .notCommitted ∧
    Justifies true (absentSplit true).history .notCommitted :=
  ⟨rfl, split_append_countermodel, atomic_journal_negative rfl⟩

private theorem split_positive_control :
    (absentSplit false).history = (absentSplit true).history ∧
    (absentSplit true).state.committed = true ∧
    presentSplit.history.getLast? = some (.journal true true true true) :=
  ⟨rfl, rfl, rfl⟩

private theorem receipt_history_not_discharge : Justifies true retiredReceipt.history .committed ∧
    ¬ Justifies true retiredReceipt.history .discharged :=
  ⟨retired_receipt_committed rfl, retired_receipt_not_authority.2.1⟩

private theorem current_kind_not_historical : ¬ Justifies true (currentReceipt false).history .committed :=
  fun claim => Bool.false_ne_true (claim _ (currentReceipt false).run)

private theorem current_receipt_pair :
    (currentReceipt false).history = (currentReceipt true).history ∧
    (currentReceipt false).state.committed ≠ (currentReceipt true).state.committed :=
  ⟨rfl, Bool.false_ne_true⟩

private def redeemPermitted (s : State) (g : Generation) : Bool :=
  decide (s.replacement = true ∧ g = .current)

private theorem redeemPermitted_exact (s : State) (g : Generation) :
    redeemPermitted s g = true ↔ commandSource.permitted s (.redeem g) := by
  exact decide_eq_true_iff

private structure Redemption (s : State) (g : Generation) where
  reply : Reply
  state : State
  edge : commandSource.step s (.redeem g) reply state

private def rejected : Redemption retiredReceipt.state .retired :=
  ⟨.rejected, retiredReceipt.state, ⟨rfl, rfl⟩⟩
private def accepted : Redemption retiredReceipt.state .current :=
  ⟨.accepted, { retiredReceipt.state with pending := false }, ⟨rfl, rfl, rfl⟩⟩

private theorem rejected_keeps_state : rejected.state = retiredReceipt.state := rejected.edge.2

private def redeemPolicy (g : Generation) : Moore (Action Cmd Report) Reply Bool where
  move active := if active then .cont (.redeem g) else .stop .committed
  update _ _ := false

private theorem retired_command_check :
    TerminalPath commandSource (redeemPolicy .retired) 1 retiredReceipt.state true rejected.state false ∧
    ¬ TerminalSafe commandSource (redeemPolicy .retired) 1 retiredReceipt.state true := by
  refine ⟨.next rfl (o := rejected.reply) rejected.edge (.here ..), ?_⟩
  intro safe
  have ready : Ready commandSource.toSource retiredReceipt.state (.redeem .retired) := safe _ _ (.here ..)
  exact Generation.noConfusion ready.1.2

private theorem current_command_check :
    Ready commandSource.toSource retiredReceipt.state (.redeem .current) ∧
    commandSource.terminal accepted.state .discharged :=
  ⟨⟨⟨rfl, rfl⟩, accepted.reply, accepted.state, accepted.edge⟩, rfl⟩

private def publicJson : Public → FindingValue
  | .quiet => .arr [.str "quiet"]
  | .cut => .arr [.str "cut"]
  | .fenced => .arr [.str "fenced"]
  | .drained => .arr [.str "drained"]
  | .joined did => .arr [.str "joined", .bool did]
  | .journal same covered record closed => .arr [.str "journal", .bool same, .bool covered, .bool record, .bool closed]
  | .receipt .retired => .arr [.str "receipt", .str "retired"]
  | .receipt .current => .arr [.str "receipt", .str "current"]

private def commandJson : Reply → FindingValue
  | .accepted => .arr [.str "accepted"]
  | .rejected => .arr [.str "rejected"]

private def traceJson (p : Trace a s) : FindingValue := .arr (p.history.map publicJson)
private def lastJson (p : Trace a s) : FindingValue :=
  match p.history.getLast? with
  | some o => publicJson o
  | none => .null

private def field (ps : List (Trace a s)) (f : State → Bool) : FindingValue := FindingValue.encode (ps.map fun p => f p.state)
private def spectrum (ps : List (Trace a s)) : FindingValue :=
  FindingValue.encode ([false, true].filter fun b => ps.any fun p => decide (p.state.committed = b))
private def allTrue (ps : List (Trace a s)) (r : Report) : FindingValue :=
  .bool (ps.all fun p => truthBit p.state r)

private def plantBits (s : State) : List Bool :=
  replacementInput s ++ [s.live, s.fenced, s.committed, s.pending]
private def attestation (s : State) : List Bool := [(attest s).1, (attest s).2]

def cases : List (String × FindingValue) :=
  let noLoss := lostWorld false
  let yesLoss := lostWorld true
  let fences := [fenced false, fenced true]
  let drains := [drained false, drained true]
  let openWorlds := [openJournal false, openJournal true]
  let later := [lateDrain (openJournal false) rfl, lateDrain (openJournal true) rfl]
  let yesGap := gap true
  [ ("m2-live-loss", FindingValue.obj
      [("history", traceJson noLoss), ("replacement", FindingValue.encode (replacementInput noLoss.state)),
       ("sameReplacement", FindingValue.encode (decide (replacementInput noLoss.state = replacementInput yesLoss.state))),
       ("oldPeerLive", field [noLoss, yesLoss] State.live), ("pending", field [noLoss, yesLoss] State.pending),
       ("committed", field [noLoss, yesLoss] State.committed), ("negativeAtZero", FindingValue.encode ([noLoss, yesLoss].map lossZero))]),
    ("m2-fence-retrospective", FindingValue.obj
      [("history", traceJson (fenced false)), ("committed", spectrum fences), ("live", field fences State.live),
       ("fenced", field fences State.fenced), ("negativeTruth", field fences (fun s => truthBit s .notCommitted))]),
    ("m2-drain-retrospective", FindingValue.obj
      [("history", traceJson (drained false)), ("committed", spectrum drains), ("quiescent", field drains (fun s => !s.live)),
       ("joinReplies", .arr [lastJson (joined false), lastJson (joined true)])]),
    ("m2-fence-future", FindingValue.obj
      [("history", traceJson (fenced false)), ("fencedCommitted", field fences State.committed),
       ("commitEnabled", field fences canCommit),
       ("futureCommitted", .arr [spectrum [fencedSuffix false], spectrum [fencedSuffix true]]),
       ("continuations", .arr [traceJson (fencedSuffix false), traceJson (fencedSuffix true)])]),
    ("m2-authoritative-negative", FindingValue.obj
      [("history", traceJson (drained false)), ("joinBeforeFence", field [quiet true false, quiet true true] canJoin),
       ("joinWhileLive", field fences canJoin), ("joined", .arr [lastJson (joined false), lastJson (joined true)]),
       ("negativeTruth", field [joined false, joined true] (fun s => truthBit s .notCommitted)),
       ("negativeJustified", allTrue [joined false] .notCommitted)]),
    ("m2-atomic-journal", FindingValue.obj
      [("history", traceJson absentAtomic), ("committed", spectrum [absentAtomic]),
       ("negativeJustified", allTrue [absentAtomic] .notCommitted), ("priorCommitInspection", lastJson presentAtomic),
       ("priorCommitRecord", .bool presentAtomic.state.record)]),
    ("m2-coverage-gap", FindingValue.obj
      [("history", traceJson yesGap), ("committed", spectrum [gap false, yesGap]),
       ("negativeJustified", allTrue [gap false, yesGap] .notCommitted), ("sameJournal", .bool yesGap.state.journalIdentity),
       ("covered", .bool yesGap.state.covered), ("closedAtCut", .bool (!yesGap.state.liveAtCut)),
       ("localMemo", .bool yesGap.state.localMemo), ("record", .bool yesGap.state.record)]),
    ("m2-no-quiescence", FindingValue.obj
      [("history", traceJson (openJournal false)), ("committed", spectrum openWorlds),
       ("attestations", FindingValue.encode (openWorlds.map fun p => attestation p.state)),
       ("liveAtCut", field openWorlds State.liveAtCut), ("liveAfterDrain", field later State.live),
       ("liveAtCutAfterDrain", field later State.liveAtCut), ("postDrainJournal", .arr (later.map lastJson)),
       ("negativeJustified", allTrue openWorlds .notCommitted)]),
    ("m2-split-append", FindingValue.obj
      [("history", traceJson (absentSplit true)), ("splitCommitted", spectrum [absentSplit false, absentSplit true]),
       ("atomicCommitted", spectrum [absentAtomicAfterQuiet]),
       ("splitNegativeJustified", allTrue [absentSplit false, absentSplit true] .notCommitted),
       ("atomicNegativeJustified", allTrue [absentAtomicAfterQuiet] .notCommitted),
       ("splitAfterAppend", lastJson presentSplit)]),
    ("m2-retired-fact", FindingValue.obj
      [("history", traceJson retiredReceipt), ("retiredCommitted", spectrum [retiredReceipt]),
       ("retiredPending", field [retiredReceipt] State.pending), ("historicalTruth", allTrue [retiredReceipt] .committed),
       ("currentCommitted", spectrum [currentReceipt false, currentReceipt true]),
       ("currentPending", field [currentReceipt false, currentReceipt true] State.pending)]),
    ("m2-retired-redeem", FindingValue.obj
      [("history", traceJson retiredReceipt), ("pendingAtReceipt", .bool retiredReceipt.state.pending),
       ("retiredPermitted", .bool (redeemPermitted retiredReceipt.state .retired)),
       ("retiredReply", commandJson rejected.reply),
       ("retiredUnchanged", FindingValue.encode (decide (plantBits rejected.state = plantBits retiredReceipt.state))),
       ("pendingAfterRetired", .bool rejected.state.pending),
       ("currentPermitted", .bool (redeemPermitted retiredReceipt.state .current)),
       ("currentReply", commandJson accepted.reply), ("pendingAfterCurrent", .bool accepted.state.pending),
       ("dischargedAfter", FindingValue.encode ([rejected.state, accepted.state].map fun s => truthBit s .discharged))]) ]

end Core3FindingM2
