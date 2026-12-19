import Core3FindingValue
import NegativeEvidence
import SplitWinnerRefinement

namespace Core3FindingM1
open SourceOracle
open Core3 (Moore)

-- Traverse the pinned table without a second implementation of its rows.
-- Keep the command and observed reply paired, even under projection.
private def selectRows (e : TermEnum S A O D) (view : O → String)
    (ss : List S) (a : A) (reply : String) : List S :=
  ss.flatMap fun s => (e.successors s a).filterMap fun (o, t) =>
    if view o == reply then some t else none

private def replay (e : TermEnum S A O D) (view : O → String) :
    List (A × String) → List S → List S
  | [], ss => ss
  | (a, r) :: xs, ss => replay e view xs (selectRows e view ss a r)

private def readyAlong (e : TermEnum S A O D) (view : O → String) :
    List (A × String) → List S → Bool
  | [], ss => !ss.isEmpty
  | (a, r) :: xs, ss =>
    !ss.isEmpty && ss.all (fun s => readyTest (e.permitted s a) (e.successors s a)) &&
      readyAlong e view xs (selectRows e view ss a r)

private def belief (e : TermEnum S A O D) (reports : List D) (ss : List S) : List Bool :=
  reports.map fun d => !ss.isEmpty && ss.all fun s => e.terminal s d

namespace Start
open StartEvidence

private def initial : State := {}
private def rejected : State := { rejected := true }
private def prior : State := { earlierCommit := true, rejected := true }
private def launched : State := { launched := true }
private def launchedThenEarlier : State := { launched := true, earlierCommit := true }
private def weakRejected : State := { launched := true, rejected := true }

private def notice : Obs := .inr .notStarted
private def earlier : Obs := .inl .earlierCommit
private def launchReply : Obs := .inl .launched
private def guardedWord := [notice]
private def priorWord := [earlier, notice]
private def weakWord := [launchReply, notice]

private def replyName : Obs → String
  | .inl .earlierCommit => "earlierCommit"
  | .inl .launched => "launched"
  | .inr .notStarted => "notStarted"

private def moveName : Action Cmd Report → String
  | .cont .launch => "launch"
  | .cont .observe => "observe"
  | .stop .attemptNotStarted => "attemptNotStarted"
  | .stop .operationNotCommitted => "operationNotCommitted"

private def attemptNegative (s : State) := !s.launched
private def operationNegative (s : State) := !s.earlierCommit
private def canNotice (weak : Bool) (s : State) := !s.rejected && (weak || !s.launched)
private def observeReady (weak : Bool) (s : State) :=
  !s.rejected && (canNotice weak s || !s.earlierCommit)

private theorem noticeGuard (weak : Bool) (s : State) :
    canNotice weak s = true ↔ ∃ t, ObservedNotStarted weak s notice t := by
  rcases s with ⟨earlierCommit, didLaunch, didReject⟩
  cases weak <;> cases didLaunch <;> cases didReject <;>
    simp [canNotice, ObservedNotStarted, notice]

private theorem guardedPath :
    ObsPath (source false) (receiver false) guardedWord initial none rejected (some true) :=
  .next rfl (Step.receive (.reject ⟨rfl, rfl, .inr rfl, rfl⟩)) (.here _ _)

private theorem guardedTruth :
    JustifiesStop (source false) (receiver false) id initial none guardedWord .attemptNotStarted ∧
    (source false).terminal rejected .attemptNotStarted :=
  ⟨observedNotStarted_justifies rfl, notStarted_at_end guardedPath rfl⟩

private theorem rejectionNotReady (a : Cmd) : ¬ Ready (source false).toSource rejected a :=
  fun h => Bool.false_ne_true h.1.symm

private theorem priorPath :
    ObsPath (source false) (receiver false) priorWord initial none prior (some true) :=
  .next rfl (Step.receive (.earlierCommit rfl))
    (.next rfl (Step.receive (.reject ⟨rfl, rfl, .inr rfl, rfl⟩)) (.here _ _))

private theorem priorEvidence :
    JustifiesStop (source false) (receiver false) id initial none priorWord .attemptNotStarted ∧
    ¬ JustifiesStop (source false) (receiver false) id initial none priorWord .operationNotCommitted ∧
    (receiver false).move ((receiver false).run none priorWord) = .stop .attemptNotStarted :=
  earlier_attempt_committed

private theorem launchStillSet : launchedThenEarlier.launched = true := by
  have tail : ObsPath (source false) (receiver true) [earlier] launched (some false)
      launchedThenEarlier (some false) := .next rfl (Step.receive (.earlierCommit rfl)) (.here _ _)
  exact launch_persists tail rfl

private theorem strongNeverNoticesAfterLaunch (t : State) :
    ¬ (source false).step launched .observe notice t := by
  intro edge
  change Step false launched .observe (.inr .notStarted) t at edge
  cases edge with
  | receive env =>
    cases env with
    | reject guard =>
      have impossible := (noticeGuard false launched).mpr ⟨_, guard⟩
      nomatch impossible

private theorem weakEvidence :
    ObsPath (source true) (receiver true) weakWord initial none weakRejected (some true) ∧
    ¬ TerminalSafe (source true) (receiver true) 2 initial none :=
  weakened_guard_after_launch

private def stopAt (launchFirst : Bool) (word : List Obs) : String :=
  let ctl := receiver launchFirst
  moveName (ctl.move (ctl.run none word))

private def guardedJson : FindingValue := FindingValue.obj [
  ("word", FindingValue.encode (guardedWord.map replyName)), ("launched", FindingValue.encode rejected.launched),
  ("attemptNotStarted", FindingValue.encode (attemptNegative rejected)), ("stop", FindingValue.encode (stopAt false guardedWord)),
  ("nextObserveReady", FindingValue.encode (observeReady false rejected)),
  ("postLaunchNotice", FindingValue.encode (canNotice false launched)),
  ("launchPersists", FindingValue.encode launchedThenEarlier.launched)]

private def priorJson : FindingValue := FindingValue.obj [
  ("word", FindingValue.encode (priorWord.map replyName)), ("launched", FindingValue.encode prior.launched),
  ("earlierCommit", FindingValue.encode prior.earlierCommit), ("stop", FindingValue.encode (stopAt false priorWord)),
  ("attemptNotStarted", FindingValue.encode (attemptNegative prior)),
  ("operationNotCommitted", FindingValue.encode (operationNegative prior))]

private def weakJson : FindingValue := FindingValue.obj [
  ("word", FindingValue.encode (weakWord.map replyName)), ("strongReachable", FindingValue.encode (canNotice false launched)),
  ("weakReachable", FindingValue.encode (canNotice true launched)), ("launched", FindingValue.encode weakRejected.launched),
  ("stop", FindingValue.encode (stopAt true weakWord)),
  ("stopSafeAt2", FindingValue.encode (attemptNegative weakRejected))]

def cases : List (String × FindingValue) :=
  [("m1-guarded-nonstart", guardedJson), ("m1-prior-attempt", priorJson),
   ("m1-weak-launch-guard", weakJson)]
end Start

namespace Readback
open SourceOracle.Contracts.CrashReadbackRace

private def rowName : Obs → String
  | .readbackDone => "readbackDone"
  | .readbackNotDone => "readbackNotDone"

private def moveName : Action Unit Diagnosis → String
  | .cont _ => "read"
  | .stop .done => "done"
  | .stop .notDone => "notDone"
  | .stop .unknown => "unknown"

private def reports : List Diagnosis := [.notDone, .done, .unknown]
private def live := table.successors (.waiting false true) ()
private def absent := table.successors (.waiting false false) ()
private def done := table.successors (.waiting true false) ()

private theorem finiteRows :
    live = [(.readbackNotDone, .settled false), (.readbackNotDone, .settled true)] ∧
    absent = [(.readbackNotDone, .settled false)] ∧ done = [(.readbackDone, .settled true)] := by decide

private theorem liveReadCuts :
    ObsPath source (controller false) [.readbackNotDone] (.waiting false true) none
      (.settled false) (some .unknown) ∧
    ObsPath source (controller false) [.readbackNotDone] (.waiting false true) none
      (.settled true) (some .unknown) :=
  ⟨.next rfl Step.notDone (.here _ _), .next rfl Step.lateWrite (.here _ _)⟩

private theorem liveDefinites :
    ¬ source.terminal (.settled false) .done ∧ ¬ source.terminal (.settled true) .notDone :=
  ⟨id, id⟩

private theorem readbackPolicy :
    ReachesStop source (controller false) 1 (.waiting false true) none ∧
    (controller false).move ((controller false).update none .readbackNotDone) = .stop .unknown :=
  NegativeEvidence.readback_witness

private theorem quiescentPolicy :
    ReachesStop source (controller true) 1 (.waiting false false) none ∧
    ReachesStop source (controller true) 1 (.waiting true false) none :=
  ⟨quiescent_definite false, quiescent_definite true⟩

private theorem afterReadCannotContinue (b : Bool) : ¬ Ready source.toSource (.settled b) () :=
  fun h => h.1

private def row (quiescent : Bool) (p : Obs × State) : FindingValue :=
  let (o, s) := p
  let ctl := controller quiescent
  FindingValue.obj [
    ("reply", FindingValue.encode (rowName o)),
    ("settled", match s with | .settled did => FindingValue.encode did | .waiting .. => FindingValue.null),
    ("truth", FindingValue.encode (reports.map (table.terminal s))),
    ("canRead", FindingValue.encode (readyTest (table.permitted s ()) (table.successors s ()))),
    ("stop", FindingValue.encode (moveName (ctl.move (ctl.update none o))))]

def cases : List (String × FindingValue) := [
  ("m1-live-readback", FindingValue.obj [
    ("rows", FindingValue.encode (live.map (row false))),
    ("commonTruth", FindingValue.encode (belief table reports (live.map Prod.snd)))]),
  ("m1-quiescent-readback-control", FindingValue.obj [
    ("fromAbsent", FindingValue.encode (absent.map (row true))), ("fromDone", FindingValue.encode (done.map (row true)))])]
end Readback

private def reportName : RemoteDelegation.Report → String
  | .notCommitted => "notCommitted"
  | .committed => "committed"

private def joinedName : RemoteDelegation.Report → String
  | .notCommitted => "joinedNotCommitted"
  | .committed => "joinedCommitted"

private def reports : List RemoteDelegation.Report := [.notCommitted, .committed]
private def worlds := [false, true]

namespace Remote
open RemoteDelegation
open RemotePublicEvidence (cutHistory joinedState route)

private def localCtl (k : Nat) : Moore LocalCmd (Option LocalReply) Unit :=
  ⟨fun _ => .dispatch k, fun _ _ => ()⟩
private def recipientCtl : Moore Unit RecipientReply Unit :=
  ⟨fun _ => (), fun _ _ => ()⟩
private def guessing : Moore (Action Bool Report) Public Nat where
  move n := if n = 0 then .cont false else if n < 4 then .cont true else .stop .notCommitted
  update n _ := n + 1
private def policy := RemotePublicEvidence.projected pubLocal (localCtl 0) recipientCtl guessing
private def initial : Unit × Unit × Nat := ((), (), 0)
private def localPub (o : Obs) : Public := pubLocal (route o)
private def visiblePub (o : Obs) : Public := pubRecipient true (route o)

private theorem exactCuts :
    cutHistory false ≠ cutHistory true ∧
    (cutHistory false).map localPub = (cutHistory true).map localPub ∧
    ObsPath (source true true 0) policy (cutHistory false) start initial (joinedState 0 [])
      (policy.run initial (cutHistory false)) ∧
    ObsPath (source true true 0) policy (cutHistory true) start initial (joinedState 0 [0])
      (policy.run initial (cutHistory true)) ∧
    ¬ TerminalSafe (source true true 0) policy 4 start initial :=
  RemotePublicEvidence.lossy_public_stop_unsafe

private theorem hiddenRefutesBoth (d : Report) :
    ¬ JustifiesStop (source true true 0) policy localPub start initial
      ((cutHistory true).map localPub) d := by
  cases d with
  | committed =>
    exact not_justifiesStop_of_counterexample (t := joinedState 0 [])
      ⟨cutHistory false, _, exactCuts.2.1, exactCuts.2.2.1⟩ (fun bad => nomatch bad.2.2)
  | notCommitted =>
    exact not_justifiesStop_of_counterexample (t := joinedState 0 [0])
      ⟨cutHistory true, _, rfl, exactCuts.2.2.2.1⟩ (fun bad => nomatch bad.2.2)

private def localName : LocalReply → String
  | .sent => "sent"
  | .revoked => "revoked"
  | .received => "received"
  | .rejected => "rejected"

private def obsName : Obs → String
  | none => "none"
  | some (.inl o) => localName o
  | some (.inr .waiting) => "waiting"
  | some (.inr .fenced) => "fenced"
  | some (.inr .completed) => "completed"
  | some (.inr (.joined d)) => joinedName d

private def pubName : Public → String
  | .localReply o => localName o
  | .quiet => "quiet"
  | .joined d => joinedName d

private def cmdWord : List Cmd := [.inl (.dispatch 0), .inr (), .inr (), .inr ()]
private def table := enumeration true true 0
private def ends (project : Obs → String) (b : Bool) : List State :=
  replay table project (cmdWord.zip ((cutHistory b).map project)) [start]

private theorem projectionSeparates :
    (cutHistory false).map (pubName ∘ visiblePub) ≠ (cutHistory true).map (pubName ∘ visiblePub) := by decide

private theorem replayExact :
    ends obsName false = [joinedState 0 []] ∧ ends obsName true = [joinedState 0 [0]] := by decide

private def json : FindingValue :=
  let hidden := pubName ∘ localPub
  let visible := pubName ∘ visiblePub
  let localTruth := belief table reports (ends hidden true)
  let move := policy.move (policy.run initial (cutHistory true))
  FindingValue.obj [
    ("privateWords", FindingValue.encode (worlds.map fun b => (cutHistory b).map obsName)),
    ("localWord", FindingValue.encode ((cutHistory true).map hidden)),
    ("visibleWords", FindingValue.encode (worlds.map fun b => (cutHistory b).map visible)),
    ("cutTruth", FindingValue.encode (worlds.map fun b => belief table reports (ends obsName b))),
    ("localJustifies", FindingValue.encode localTruth),
    ("visibleJustifies", FindingValue.encode (worlds.map fun b => belief table reports (ends visible b))),
    ("stop", match move with | .cont _ => FindingValue.null | .stop d => FindingValue.encode (reportName d)),
    ("stopSafeAt4", FindingValue.encode (match move with
      | .cont _ => false
      | .stop d => belief table [d] (ends hidden true) == [true]))]

def cases : List (String × FindingValue) := [("m1-public-counterexample", json)]
end Remote

namespace Split
open SplitWinnerRefinement
open RemoteDelegation (Report)

private def commands : List Command := [.grant, .dispatch 0, .commit, .installFence, .installFence, .joinAck]
private def cmdWord : List Cmd := commands.map Sum.inl
private def peer : Moore Command (Option Reply) (List Command) :=
  ⟨fun xs => xs.headD .joinAck, fun xs _ => xs.drop 1⟩
private def scheduler : Moore (Action Bool Report) (Option Report) (Nat × Option Report) where
  move m := (m.2.or (if m.1 < commands.length then none else (none : Option Report))).elim
    (.cont false) Action.stop
  update m o := (m.1 + 1, o)
private def policy (pub : Routed → Option Report) :=
  (publicProjectedTermController pub peer peer scheduler).map id (fun _ o => route o)
private def initial : List Command × List Command × (Nat × Option Report) :=
  (commands, [], (0, none))
private def outcome (b : Bool) : Report := if b then .committed else .notCommitted
private def word (b : Bool) : List Obs :=
  [some (.inl .granted), some (.inl .dispatched), some (.inl (if b then .applied else .waiting)),
   none, some (.inl .fenced), some (.inl (.joined (outcome b)))]
private def endpoint (b : Bool) : State :=
  (({ parentBudget := 1, c1Budget := 1,
      recipient := { revoked := true, joined := true, committedKeys := if b then [0] else [] } },
    b, false), none)

private theorem pathAndTruth (b : Bool) :
    let ctl := policy pubQuiescent
    let q := ctl.run initial (word b)
    ObsPath (source 0) ctl (word b) start initial (endpoint b) q ∧
    ctl.move q = .stop (outcome b) ∧ (source 0).terminal (endpoint b) (outcome b) := by
  cases b
  · exact fenced_join_witness
  · exact split_stop_reachable_and_truthful true

private theorem readyAndSafe : TerminalSafe (source 0) (policy pubQuiescent) 6 start initial :=
  pubQuiescent_terminalSafe 6

private theorem authoritativeNegative :
    JustifiesStop (source 0) (policy pubQuiescent) (pubQuiescent ∘ route)
      start initial ((word false).map (pubQuiescent ∘ route)) .notCommitted :=
  fenced_join_justifies_notCommitted rfl

private theorem maskedRefutesBoth (d : Report) :
    ¬ JustifiesStop (source 0) (policy pubNoQuery) (pubNoQuery ∘ route)
      start initial ((word true).map (pubNoQuery ∘ route)) d :=
  pubNoQuery_not_justified none d

private def replyName : Reply → String
  | .waiting => "waiting"
  | .granted => "granted"
  | .refunded => "refunded"
  | .dispatched => "dispatched"
  | .applied => "applied"
  | .deduplicated => "deduplicated"
  | .rejected => "rejected"
  | .fenced => "fenced"
  | .recorded => "recorded"
  | .joined d => joinedName d

private def obsName : Obs → String
  | none => "none"
  | some (.inl o) | some (.inr o) => replyName o

private def pubName : Option Report → String
  | none => "none"
  | some d => joinedName d
private def publicView := pubName ∘ pubQuiescent ∘ route
private def maskedView := pubName ∘ pubNoQuery ∘ route
private def inputs (view : Obs → String) (b : Bool) := cmdWord.zip ((word b).map view)
private def table := enumeration 0
private def ends (view : Obs → String) (b : Bool) := replay table view (inputs view b) [start]

private theorem replayExact : ends obsName false = [endpoint false] ∧
    ends obsName true = [endpoint true] := by decide

private def json : FindingValue :=
  let ctl := policy pubQuiescent
  FindingValue.obj [
    ("privateWords", FindingValue.encode (worlds.map fun b => (word b).map obsName)),
    ("publicWords", FindingValue.encode (worlds.map fun b => (word b).map publicView)),
    ("maskedWord", FindingValue.encode ((word true).map maskedView)),
    ("cutTruth", FindingValue.encode (worlds.map fun b => belief table reports (ends obsName b))),
    ("maskedJustifies", FindingValue.encode (belief table reports (ends maskedView true))),
    ("visibleJustifies", FindingValue.encode (worlds.map fun b => belief table reports (ends publicView b))),
    ("readyAlong", FindingValue.encode (worlds.map fun b => readyAlong table obsName (inputs obsName b) [start])),
    ("stops", FindingValue.encode (worlds.map fun b => match ctl.move (ctl.run initial (word b)) with
      | .cont _ => FindingValue.null | .stop d => FindingValue.encode (reportName d)))]

def cases : List (String × FindingValue) := [("m1-authoritative-stop", json)]
end Split

def cases : List (String × FindingValue) := Start.cases ++ Remote.cases ++ Readback.cases ++ Split.cases
end Core3FindingM1
