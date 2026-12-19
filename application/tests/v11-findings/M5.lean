import Core3FindingValue
import Handoff

namespace Core3FindingM5
open SourceOracle
open Core3 (Moore)

namespace Flight
open SourceOracle.Handoff SourceOracle.Handoff.InFlight

private def bits : List Bool := [false, true]
private def cutReply (b : Bool) : OldObs := (.cut,b)
private def history : List Public := [(cutReply false).1]
private def oldMemory (b : Bool) := oldCtl.update none (cutReply b)
private def boot (b : Bool) := initial history (shared (.pending b))

private theorem reached (b : Bool) :
    ObsPath oldSource oldCtl [cutReply b] .fresh none (.pending b) (oldMemory b) ∧
    oldCtl.move (oldMemory b) = .cont (.oldService b) ∧ shared (.pending b) = true :=
  reached_cut b

private theorem compatible (b : Bool) :
    PublicCompatible oldSource oldCtl Prod.fst .fresh none history (.pending b) :=
  ⟨[cutReply b], oldMemory b, rfl, (reached b).1⟩

private theorem cutExact {s : State}
    (h : PublicCompatible oldSource oldCtl Prod.fst .fresh none history s) :
    ∃ b, s = .pending b := by
  obtain ⟨xs, q, h, p⟩ := h
  cases p with
  | here => cases h
  | @next _ _ _ _ _ a o ys move edge tail =>
    have nil : ys = [] := List.map_eq_nil_iff.mp (List.cons.inj h).2
    subst ys
    cases tail
    change OldStep _ _ _ _ at edge
    cases edge
    exact ⟨_,rfl⟩

private def cells (excluded : Option Bool) : List (State × Bool) :=
  (bits.filter fun b => excluded != some b).map (fun b => (.pending b, boot b)) ++
    bits.map (fun b => (.settled b, true))

private theorem exactRows : TermCorresponds newSource enumeration :=
  ⟨⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩

private theorem invariant : TerminalInvariant enumeration (replacement .unknown) (cells none) :=
  (certifyTerminal_iff.mp (show certifyTerminal enumeration (replacement .unknown)
    (cells none) (.pending false) (boot false) = true by decide)).2

private theorem covered : ∀ s, PublicCompatible oldSource oldCtl Prod.fst .fresh none history s →
    (s, initial history (shared s)) ∈ cells none ∧
      TerminalInvariant enumeration (replacement .unknown) (cells none) := by
  intro s h
  obtain ⟨b,rfl⟩ := cutExact h
  refine ⟨?_, invariant⟩
  cases b <;> decide

private theorem fullSafe (n : Nat) (did : Bool) :
    TerminalSafe newSource (replacement .unknown) n (.pending did) (boot did) :=
  safe_handoff exactRows Prod.fst shared initial (fun _ _ => cells none) covered _ (compatible did) n

private theorem omission (b : Bool) :
    (¬ ∀ s, PublicCompatible oldSource oldCtl Prod.fst .fresh none history s →
      (s, initial history (shared s)) ∈ cells (some b)) ∧
    ((.pending (!b), boot (!b)) ∈ cells (some b) ∧
      TerminalInvariant enumeration (replacement .unknown) (cells (some b))) := by
  constructor
  · intro all
    have missing : (.pending b, boot b) ∉ cells (some b) := by cases b <;> decide
    exact missing (all _ (compatible b))
  · apply certifyTerminal_iff.mp
    cases b <;> decide

private def publicName : Public → String
  | .cut => "cut"
  | .oldAck => "oldAck"
  | .newAck => "newAck"

private def oldMove : Action OldCmd Report → FindingValue
  | .cont .prepare => .arr [.str "prepare"]
  | .cont (.oldService b) => .arr [.str "oldService", .bool b]
  | .stop _ => .arr [.str "stop"]

private def newMove : Action NewCmd Report → String
  | .cont .service => "service"
  | .stop .unknown => "stopUnknown"
  | .stop (.definite false) => "stopFalse"
  | .stop (.definite true) => "stopTrue"

private def omissions : List (Option Bool) := [none, some false, some true]
private def includes (excluded : Option Bool) (b : Bool) : Bool :=
  decide ((.pending b, boot b) ∈ cells excluded)

private def keepServing : Moore (Action NewCmd Report) Public Bool :=
  { replacement .unknown with move := fun _ => .cont .service }

private def available (s : State) := enumeration.successors s .service

private theorem exactService (b : Bool) :
    available (.pending b) = [(.newAck,.settled b)] ∧
    available (.settled b) = [(.newAck,.settled b)] ∧
    Ready newSource.toSource (.pending b) .service ∧ Ready newSource.toSource (.settled b) .service :=
  ⟨rfl, rfl, ⟨rfl, _, _, List.mem_cons_self⟩, ⟨rfl, _, _, List.mem_cons_self⟩⟩

private theorem continuingSafe (b : Bool) (n : Nat) :
    TerminalSafe newSource keepServing n (.pending b) (boot b) := by
  have pass : certifyTerminal enumeration keepServing (cells none) (.pending b) (boot b) = true := by
    cases b <;> decide
  obtain ⟨member, inv⟩ := certifyTerminal_iff.mp pass
  exact terminalInvariant_safe exactRows inv member n

private theorem noDefinite : ¬ GuaranteesDefinite keepServing initial :=
  no_safe_definite_resolution keepServing initial continuingSafe

private def serviceRows (ctl : Moore (Action NewCmd Report) Public Bool) (s : State) (m : Bool) :=
  match ctl.move m with
  | .cont a => enumeration.successors s a
  | .stop _ => []

private def after (r : Report) (b : Bool) : List (Public × State × Bool) :=
  let ctl := replacement r
  (serviceRows ctl (.pending b) (boot b)).map fun (o,s) => (o,s,ctl.update (boot b) o)

private theorem unknownDelivery (b : Bool) :
    ReachesStop newSource (replacement .unknown) 1 (.pending b) (boot b) ∧
    ObsPath newSource (replacement .unknown) [.newAck] (.pending b) (boot b) (.settled b) true :=
  unknown_stops_and_discharges.1 b

private theorem noPendingUnknown (b : Bool) : ¬ newSource.terminal (.pending b) .unknown := by
  change ¬ false = true
  exact Bool.false_ne_true

private theorem guessBehavior : GuaranteesDefinite (replacement (.definite false)) initial ∧
    ¬ TerminalSafe newSource (replacement (.definite false)) 1 (.pending true) (boot true) :=
  guess_definite_unsafe

private theorem guessPath (b : Bool) :
    ObsPath newSource (replacement (.definite false)) [.newAck] (.pending b) (boot b) (.settled b) true ∧
    (replacement (.definite false)).move true = .stop (.definite false) :=
  ⟨.next rfl (List.mem_cons_self) (.here ..), rfl⟩

private theorem definiteMatrix :
    newSource.terminal (.settled false) (.definite false) ∧
    ¬ newSource.terminal (.settled false) (.definite true) ∧
    ¬ newSource.terminal (.settled true) (.definite false) ∧
    newSource.terminal (.settled true) (.definite true) :=
  ⟨rfl, Bool.false_ne_true, Bool.false_ne_true, rfl⟩

private def oldAck (b : Bool) : OldObs := (.oldAck,b)
private def oldAfter (b : Bool) := oldCtl.update (oldMemory b) (oldAck b)

private theorem oldDelivery (b : Bool) :
    ObsPath oldSource oldCtl [oldAck b] (.pending b) (oldMemory b) (.settled b) (oldAfter b) :=
  .next rfl (.service b) (.here ..)

private theorem oldBlocked (b : Bool) :
    oldCtl.move (oldAfter b) = .cont (.oldService b) ∧
      ¬ Ready oldSource.toSource (.settled b) (.oldService b) :=
  ⟨rfl, fun ready => ready.1⟩

private theorem oldExactSuffix {b xs t q}
    (p : ObsPath oldSource oldCtl xs (.pending b) (oldMemory b) t q) :
    xs = [] ∨ xs = [oldAck b] := by
  cases p with
  | here => exact Or.inl rfl
  | next _ edge tail =>
    change OldStep _ _ _ _ at edge
    cases edge
    cases tail with
    | here => exact Or.inr rfl
    | next _ edge _ =>
      change OldStep _ _ _ _ at edge
      cases edge

private theorem newExactSuffix {b xs t q}
    (p : ObsPath newSource (replacement .unknown) xs (.pending b) (boot b) t q) :
    xs = [] ∨ xs = [.newAck] := by
  cases p with
  | here => exact Or.inl rfl
  | next _ edge tail =>
    change (_,_) ∈ [(Public.newAck, State.settled b)] at edge
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp edge)
    cases tail with
    | here => exact Or.inr rfl
    | next impossible _ _ => cases impossible

private theorem ackAligned (b : Bool) :
    FutureObservationEquiv oldSource oldCtl (fun o => ackPublic o.1) (.pending b) (oldMemory b)
      newSource (replacement .unknown) ackPublic (.pending b) (boot b) :=
  (safe_handoff_ack_equiv b).2

private def oldPermitAtSettled (b : Bool) : Bool :=
  @decide (oldSource.permitted (.settled b) (.oldService b)) (inferInstanceAs (Decidable False))

private def oldSuffix (project : Public → Public) (b : Bool) : List (List String) :=
  [[], [publicName (project (oldAck b).1)]]

private def newSuffix (project : Public → Public) (b : Bool) : List (List String) :=
  [] :: (after .unknown b).map fun (o,_,_) => [publicName (project o)]

private def reports (r : Report) : List (List String) := bits.map fun b =>
  (after r b).map fun (_,_,m) => newMove ((replacement r).move m)

private def truths (r : Report) : List (List Bool) := bits.map fun b =>
  (after r b).map fun (_,s,m) => match (replacement r).move m with
    | .stop d => enumeration.terminal s d
    | .cont _ => false

private def replies (r : Report) : List (List String) := bits.map fun b =>
  (after r b).map fun (o,_,_) => publicName o

def cutCase : FindingValue := FindingValue.obj [
  ("history", FindingValue.encode (history.map publicName)),
  ("busy", FindingValue.encode (bits.map fun b => shared (.pending b))),
  ("oldMemory", FindingValue.encode (bits.map fun b => (oldMemory b).getD false)),
  ("oldOffers", .arr (bits.map fun b => oldMove (oldCtl.move (oldMemory b)))),
  ("boot", FindingValue.encode (bits.map boot)),
  ("coverage", FindingValue.encode (omissions.map fun excluded => bits.map (includes excluded))),
  ("retainedSafe", FindingValue.encode (omissions.map fun excluded =>
    (bits.filter (includes excluded)).map fun b =>
      certifyTerminal enumeration (replacement .unknown) (cells excluded) (.pending b) (boot b)))]

def pairCase : FindingValue := FindingValue.obj [
  ("pendingRows", FindingValue.encode (bits.map fun b => (serviceRows keepServing (.pending b) (boot b)).map
    fun (o,_) => publicName o)),
  ("settledRows", FindingValue.encode (bits.map fun b => (serviceRows keepServing (.settled b) true).map
    fun (o,_) => publicName o)),
  ("preservesBits", FindingValue.encode (bits.map fun b =>
    (available (.pending b)).all (fun (_,s) => decide (s = .settled b)) &&
      (available (.settled b)).all (fun (_,s) => decide (s = .settled b)))),
  ("settledTruth", FindingValue.encode (bits.map fun b => bits.map fun r =>
    enumeration.terminal (.settled b) (.definite r)))]

def unknownCase : FindingValue := FindingValue.obj [
  ("pendingTruth", FindingValue.encode (bits.map fun b => enumeration.terminal (.pending b) .unknown)),
  ("replies", FindingValue.encode (replies .unknown)),
  ("moves", FindingValue.encode (reports .unknown)),
  ("truthful", FindingValue.encode (truths .unknown)),
  ("furtherService", FindingValue.encode (bits.map fun b => (after .unknown b).any fun (_,s,m) =>
    !(serviceRows (replacement .unknown) s m).isEmpty))]

def guessCase : FindingValue := FindingValue.obj [
  ("replies", FindingValue.encode (replies (.definite false))),
  ("moves", FindingValue.encode (reports (.definite false))),
  ("truthful", FindingValue.encode (truths (.definite false)))]

def suffixCase : FindingValue := FindingValue.obj [
  ("oldRaw", FindingValue.encode (bits.map (oldSuffix id))),
  ("newRaw", FindingValue.encode (bits.map (newSuffix id))),
  ("oldPublic", FindingValue.encode (bits.map (oldSuffix ackPublic))),
  ("newPublic", FindingValue.encode (bits.map (newSuffix ackPublic))),
  ("oldFinalMove", .arr (bits.map fun b => oldMove (oldCtl.move (oldAfter b)))),
  ("oldReady", FindingValue.encode (bits.map oldPermitAtSettled)),
  ("newFinalMove", FindingValue.encode (reports .unknown)),
  ("newTruth", FindingValue.encode (truths .unknown))]

end Flight

namespace RankProbe
open SourceOracle.Handoff SourceOracle.SharedRank

private def scheduler : Moore (Action Bool Report) Obs Bool :=
  ⟨fun m => if m then .stop .done else .cont false, ctl.update⟩

private def replacementCtl := publicProjectedTermController id localCtl peerCtl scheduler

-- Match the private boot in the named witness, with only public/shared inputs.
private def boot (_ : List Obs) (_ : Bool) : Bool × Bool × Bool := (false,true,false)
private def history : List Obs := [.inr true]
private def atCut := boot history reduced.1

private theorem transferred :
    ObsPath (source false) ctl history start false reduced false ∧
    (∀ u q, ¬ SupplyPath (composedSource false) replacementCtl composedSupply
      (fun s => s.2.1 ≠ true) 1 reduced atCut u q) ∧
    ObsPath (composedSource false) replacementCtl [.inl .finished] reduced atCut finished
      (true,true,true) ∧ replacementCtl.move (true,true,true) = .stop .done :=
  RankTransfer.transferred_shared_rank

private def covered (s : State) : Bool :=
  let m := boot history s.1
  decide (((s.1,s.2.1),m.1) ∈ localCert) &&
    decide (((s.1,s.2.2),m.2.1) ∈ peerCells)

private theorem cutExact {s : State}
    (h : PublicCompatible (source false) ctl id start false history s) : s = reduced := by
  obtain ⟨xs,q,eq,p⟩ := h
  rw [List.map_id] at eq
  subst xs
  cases p with
  | next _ edge tail =>
    cases tail
    change (.inr true,s) ∈ envRows false start at edge
    simp [envRows, sharedComposeEnum, left, right, start] at edge
    rcases edge with ⟨rfl,rfl,rfl⟩
    rfl

private theorem transferredBound (u : State) (q : Bool × Bool × Bool) :
    ¬ SupplyPath (composedSource false) replacementCtl composedSupply
      (fun s => s.2.1 ≠ true) 1 reduced atCut u q := by
  have reached : PublicCompatible (source false) ctl id start false history reduced :=
    ⟨history,false,rfl,transferred.1⟩
  have cover : ∀ s, PublicCompatible (source false) ctl id start false history s →
      ((s.1,s.2.1),(boot history s.1).1) ∈ localCert ∧
      ((s.1,s.2.2),(boot history s.1).2.1) ∈ peerCells := by
    intro s h
    rw [cutExact h]
    decide
  have rows : Corresponds (enumerated left) left :=
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  exact obligation_transfer safeLeft safeRight rows shared_local_certificate
    (fun _ _ h => h) (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) id id scheduler
    boot endTruth reached cover (by decide)

private def obsName : Obs → String
  | .inr true => "rightDelivered"
  | .inr false => "rightDeferred"
  | .inl .deferred => "leftDeferred"
  | .inl .prepared => "leftPrepared"
  | .inl .finished => "leftFinished"

private def oldCommand : Action Cmd Report → String
  | .cont .awaitService => "awaitService"
  | .stop .done => "stopDone"

private def command : Action (Cmd ⊕ Cmd) Report → String
  | .cont (.inl .awaitService) => "leftAwaitService"
  | .cont (.inr .awaitService) => "rightAwaitService"
  | .stop .done => "stopDone"

private def fields (s : Bool × Bool × Bool) : List Bool := [s.1,s.2.1,s.2.2]
private def ownSupply : Obs → Bool
  | .inl o => supply o
  | .inr _ => false

private def oldCutRows : List (Obs × State) :=
  match ctl.move false with
  | .cont a => ((enumeration false).successors start a).filter fun (o,_) => match o with | .inr true => true | _ => false
  | .stop _ => []

private def addressedRows : List (Obs × State) :=
  match replacementCtl.move atCut with
  | .cont a => (sharedComposeEnum left (right false)).successors reduced a
  | .stop _ => []

private theorem checkedCuts :
    oldCutRows = [(.inr true,reduced)] ∧
    addressedRows = [(.inl .deferred,reduced),(.inl .finished,finished)] := ⟨rfl,rfl⟩

private theorem actualOwnSupply : composedSupply reduced (.inl .awaitService) (.inl .finished) finished :=
  rfl

private def finalRows := addressedRows.filter fun (o,_) => ownSupply o

private def endCheck (o : Obs) (s : State) : Bool :=
  match replacementCtl.move (replacementCtl.update atCut o) with
  | .stop d => (enumeration false).terminal s d
  | .cont _ => false

def transferCase : FindingValue := FindingValue.obj [
  ("oldCommand", FindingValue.encode (oldCommand (ctl.move false))),
  ("history", FindingValue.encode (oldCutRows.map fun (o,_) => obsName o)),
  ("shared", FindingValue.encode (oldCutRows.map fun (_,s) => s.1)),
  ("cut", FindingValue.encode (oldCutRows.map fun (_,s) => fields s)),
  ("boot", FindingValue.encode (oldCutRows.map fun (_,s) => fields (boot history s.1))),
  ("covered", FindingValue.encode (oldCutRows.map fun (_,s) => covered s)),
  ("ranks", FindingValue.encode (rank ((start.1,start.2.1),false) ::
    (oldCutRows.map fun (_,s) => rank ((s.1,s.2.1),(boot history s.1).1)) ++
    (finalRows.map fun (o,s) => rank ((s.1,s.2.1),(replacementCtl.update atCut o).1)))),
  ("replacementCommand", FindingValue.encode (command (replacementCtl.move atCut))),
  ("allowed", FindingValue.encode (addressedRows.map fun (o,_) => obsName o)),
  ("pendingOneSupply", FindingValue.encode (addressedRows.any fun (o,s) => ownSupply o && !s.2.1)),
  ("finish", FindingValue.encode (finalRows.map fun (_,s) => fields s)),
  ("finishedMemory", FindingValue.encode (finalRows.map fun (o,_) => fields (replacementCtl.update atCut o))),
  ("finishSupply", FindingValue.encode (finalRows.map fun (o,_) => ownSupply o)),
  ("finalMove", FindingValue.encode (finalRows.map fun (o,_) => command (replacementCtl.move (replacementCtl.update atCut o)))),
  ("finalTruth", FindingValue.encode (finalRows.map fun (o,s) => endCheck o s))]

end RankProbe

def cases : List (String × FindingValue) := [
  ("m5-reached-handoff-cut", Flight.cutCase),
  ("m5-no-definite-resolution", Flight.pairCase),
  ("m5-unknown-safely-discharges", Flight.unknownCase),
  ("m5-definite-guess-unsafe", Flight.guessCase),
  ("m5-ack-suffix-only", Flight.suffixCase),
  ("m5-transferred-rank", RankProbe.transferCase)]

end Core3FindingM5
