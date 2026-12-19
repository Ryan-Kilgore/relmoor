import ProjectedController
import CrashBoundary
import Obligation

namespace SourceOracle
namespace Delegation
open Core3 (Moore)

/-- One credit and one delegation. Reclaim is not rollback. -/
inductive Dur where
  | fresh | live | revoked | done | quiet | reclaimedDone | reclaimedQuiet
  deriving DecidableEq

inductive ParentCmd where | spawn | revoke | reclaim
  deriving DecidableEq
inductive ChildCmd where | idle | stepWork
  deriving DecidableEq
inductive ParentObs where | waiting | spawned | revoked | tooLate | joined (effect : Bool)
  deriving DecidableEq
inductive ChildObs where | deferred | completed | idle
  deriving DecidableEq

abbrev State := Dur × Bool × Bool
abbrev Cmd := ParentCmd ⊕ ChildCmd
abbrev Reply := ParentObs ⊕ ChildObs
abbrev Obs := Option Reply

def grant : Dur → Bool
  | .live | .revoked | .done | .quiet => true
  | _ => false
def parentBudget (p : Dur) : Nat := if grant p then 0 else 1
def childBudget (p : Dur) : Nat := if grant p then 1 else 0
def revoked : Dur → Bool
  | .revoked | .quiet | .reclaimedQuiet => true
  | _ => false
def effected : Dur → Bool
  | .done | .reclaimedDone => true
  | _ => false
def quiescent : Dur → Bool
  | .done | .quiet | .reclaimedDone | .reclaimedQuiet => true
  | _ => false
def returned : Dur → Bool
  | .reclaimedDone | .reclaimedQuiet => true
  | _ => false

-- A grant remains in flight until the child acknowledges completion or
-- cancellation. A parent reclaim before that cut is a waiting response.
def parentRow (s : Dur × Bool) : ParentCmd → ParentObs × (Dur × Bool)
  | .spawn => match s.1 with
    | .fresh => (.spawned, (.live, true))
    | _ => (.waiting, s)
  | .revoke => match s.1 with
    | .live => (.revoked, (.revoked, true))
    | .done | .reclaimedDone => (.tooLate, s)
    | _ => (.waiting, s)
  | .reclaim => match s.1 with
    | .done => (.joined true, (.reclaimedDone, true))
    | .quiet => (.joined false, (.reclaimedQuiet, true))
    | .reclaimedDone => (.joined true, s)
    | .reclaimedQuiet => (.joined false, s)
    | _ => (.waiting, s)

def childRows (fenced : Bool) (s : Dur × Bool) : ChildCmd → List (ChildObs × (Dur × Bool))
  | .idle => [(.idle, s)]
  | .stepWork => match s.1 with
    | .live => [(.deferred, s), (.completed, (.done, true))]
    | .revoked => [(.deferred, s), (.completed, (if fenced then .quiet else .done, true))]
    | _ => [(.deferred, s)]

def parent : Source (Dur × Bool) ParentCmd ParentObs where
  step s a o t := (o,t) = parentRow s a
  permitted _ _ := True
def parentEnum : Enumeration (Dur × Bool) ParentCmd ParentObs where
  successors s a := [parentRow s a]
  permitted _ _ := true
def child (fenced : Bool) : Source (Dur × Bool) ChildCmd ChildObs where
  step s a o t := (o,t) ∈ childRows fenced s a
  permitted _ _ := True
def childEnum : Enumeration (Dur × Bool) ChildCmd ChildObs where
  successors := childRows true
  permitted _ _ := true

private theorem parent_rows : Corresponds parent parentEnum :=
  ⟨fun _ _ _ _ => List.mem_singleton, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩
private theorem child_rows : Corresponds (child true) childEnum :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

def base (fenced : Bool) : TermSource State Cmd Reply Unit :=
  sharedComposeTermSource parent (child fenced) (fun s _ => returned s.1 = true)
def source : TermSource State Cmd Obs Unit := envCrashTermSource (base true) (false, false)
def enumeration : TermEnum State Cmd Obs Unit :=
  envCrashTermEnum (sharedComposeTermEnum parentEnum childEnum (fun s _ => returned s.1)) (false, false)

theorem termCorresponds : TermCorresponds source enumeration :=
  envCrash_termCorresponds
    ⟨sharedCompose_corresponds parent_rows child_rows, fun _ _ => Iff.rfl⟩ (false, false)

-- A crash is delivered as a missing parent reply, not as a scheduler payload.
private def route : Obs → Option ParentObs ⊕ Option ChildObs
  | none => .inl none
  | some (.inl o) => .inl (some o)
  | some (.inr o) => .inr (some o)

private abbrev projected (p : Moore ParentCmd (Option ParentObs) M₁)
    (c : Moore ChildCmd (Option ChildObs) M₂) (sched : Moore (Action Bool Unit) Unit Ms) :=
  (projectedTermController p c sched).map id (fun _ o => route o)

private abbrev safeFrom (wasRevoked : Prop) (p : Dur) : Prop :=
  parentBudget p + childBudget p = 1 ∧
    (wasRevoked → revoked p = true ∧ effected p = false)

theorem durable_budget_and_revocation_safety {ctl : Moore (Action Cmd Unit) Obs M}
    {n s m t q} (path : TerminalPath source ctl n s m t q) :
    parentBudget t.1 + childBudget t.1 = 1 ∧
      (revoked s.1 = true → effected s.1 = false → revoked t.1 = true ∧ effected t.1 = false) := by
  have credit (p : Dur) : parentBudget p + childBudget p = 1 := by cases p <;> decide
  let wasRevoked := revoked s.1 = true ∧ effected s.1 = false
  have preserved : safeFrom wasRevoked t.1 := by
    refine envCrash_durable_invariant_terminalPath (src := base true)
      (I := safeFrom wasRevoked) (false,false) ?_ path ⟨credit s.1,id⟩
    rintro ⟨p,l,r⟩ a o ⟨p',l',r'⟩ edge inv
    refine ⟨credit p', fun first => ?_⟩
    have held := (inv.2 first).1
    cases a with
    | inl a =>
      cases o with
      | inr _ => exact False.elim edge
      | inl b =>
        have eq : (b, (p',l')) = parentRow (p,l) a := edge.1
        have hp : p' = (parentRow (p,l) a).2.1 :=
          congrArg (fun z : ParentObs × (Dur × Bool) => z.2.1) eq
        rw [hp]
        cases p <;> cases a <;> simp_all [parentRow, revoked, effected]
    | inr a =>
      cases o with
      | inl _ => exact False.elim edge
      | inr b =>
        have mem : (b, (p',r')) ∈ childRows true (p,r) a := edge.1
        cases p <;> cases a <;>
          simp_all [childRows, List.mem_cons, Prod.mk.injEq, revoked, effected]
        rcases mem with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact ⟨rfl,rfl⟩
  exact ⟨preserved.1, fun rv no => preserved.2 ⟨rv, no⟩⟩

inductive ParentMode where | spawnRun | spawnCancel | cancel | reclaim
  deriving DecidableEq

private def ctl₁ : Moore ParentCmd (Option ParentObs) ParentMode where
  move
    | .spawnRun | .spawnCancel => .spawn
    | .cancel => .revoke
    | .reclaim => .reclaim
  update p o := match p, o with
    | .spawnRun, some .spawned => .reclaim
    | .spawnCancel, some .spawned => .cancel
    | .cancel, some .revoked | .cancel, some .tooLate => .reclaim
    | _, _ => p
private def ctl₂ : Moore ChildCmd (Option ChildObs) Bool where
  move b := if b then .idle else .stepWork
  update b o := match o with | some .completed => true | _ => b
private def blindSched : Moore (Action Bool Unit) Unit Bool :=
  ⟨fun b => .cont b, fun b _ => !b⟩
def controller := projected ctl₁ ctl₂ blindSched

private def start : State := (.fresh, false, false)
private abbrev Mode := ParentMode × Bool × Bool
private def initial (cancel : Bool) : Mode :=
  (if cancel then .spawnCancel else .spawnRun, false, false)
private def certRow (p : Dur) (pm : ParentMode) (cm : Bool) (caches : List (Bool × Bool)) :
    List (State × Mode) :=
  caches.flatMap fun (l,r) => [((p,l,r),pm,cm,false), ((p,l,r),pm,cm,true)]
private def cert : List (State × Mode) :=
  let blank := [(false,false)]
  let parentBits := [(false,false), (true,false)]
  let bits := [(false,false), (false,true), (true,false), (true,true)]
  certRow .fresh .spawnRun false blank ++ certRow .fresh .spawnCancel false blank ++
  certRow .live .reclaim false parentBits ++ certRow .live .cancel false parentBits ++
  certRow .revoked .reclaim false parentBits ++
  certRow .done .cancel true bits ++ certRow .done .reclaim true bits ++
  certRow .quiet .reclaim true bits ++ certRow .reclaimedDone .reclaim true bits ++
  certRow .reclaimedQuiet .reclaim true bits

def supplyB (_ : State) (_ : Cmd) : Obs → State → Bool
  | some (.inr .completed), _ => true
  | _, _ => false
private def rank (p : State × Mode) : Nat := if quiescent p.1.1 then 0 else 1

set_option maxRecDepth 8192 in
theorem terminal_certified (cancel : Bool) :
    certifyTerminalInitial enumeration controller cert [start] (initial cancel) = true := by
  cases cancel <;> decide
set_option maxRecDepth 8192 in
theorem obligation_certified (cancel : Bool) :
    certifyObligationInitial enumeration controller cert rank (fun s => quiescent s.1)
      supplyB [start] (initial cancel) = true := by
  cases cancel <;> decide

theorem terminal_sound (cancel : Bool) (n : Nat) :
    TerminalSafe source controller n start (initial cancel) :=
  certifyTerminalInitial_sound termCorresponds (terminal_certified cancel) start List.mem_cons_self n

theorem obligation_sound (cancel : Bool) :
    (∀ z q, ¬ SupplyPath source controller (fun s a o t => supplyB s a o t = true)
      (fun s => ¬ quiescent s.1 = true) 1 start (initial cancel) z q) ∧
    (∀ n t q d, TerminalPath source controller n start (initial cancel) t q → controller.move q = .stop d →
      ∃ l r u p, l+r=n ∧ TerminalPath source controller l start (initial cancel) u p ∧
        quiescent u.1 = true ∧ TerminalPath source controller r u p t q) := by
  obtain ⟨supply, stop⟩ := certifyObligationInitial_sound termCorresponds
    (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (obligation_certified cancel) start List.mem_cons_self
  exact ⟨fun z q => supply 1 z q (by cases cancel <;> decide), stop⟩

theorem spawn_complete_join :
    TerminalPath source controller 3 start (initial false) (.reclaimedDone,true,true) (.reclaim,true,true) := by
  refine .next (t := (Dur.live,true,false)) (o := some (.inl .spawned)) rfl ⟨rfl,rfl⟩ ?_
  refine .next (t := (Dur.done,true,true)) (o := some (.inr .completed)) rfl
    ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ ?_
  exact .next (t := (Dur.reclaimedDone,true,true)) (o := some (.inl (.joined true)))
    rfl ⟨rfl,rfl⟩ (.here 0 _ _)

theorem parent_cancel_is_not_child_quiescence :
    TerminalPath source controller 3 start (initial true) (.revoked,true,false) (.reclaim,false,true) ∧
      revoked .revoked = true ∧ quiescent .revoked = false ∧
      source.step (.revoked,true,false) (.inl .reclaim) (some (.inl .waiting)) (.revoked,true,false) := by
  refine ⟨?_, rfl, rfl, ⟨rfl,rfl⟩⟩
  refine .next (t := (Dur.live,true,false)) (o := some (.inl .spawned)) rfl ⟨rfl,rfl⟩ ?_
  refine .next (t := (Dur.live,true,false)) (o := some (.inr .deferred)) rfl ⟨List.mem_cons_self,rfl⟩ ?_
  exact .next (t := (Dur.revoked,true,false)) (o := some (.inl .revoked)) rfl ⟨rfl,rfl⟩ (.here 0 _ _)

theorem fenced_completion_after_revoke :
    TerminalPath source controller 4 (.revoked,true,false) (.reclaim,false,true)
      (.reclaimedQuiet,true,true) (.reclaim,true,true) ∧ effected .reclaimedQuiet = false := by
  refine ⟨?_,rfl⟩
  refine .next (t := (Dur.revoked,false,false)) (o := none) rfl rfl ?_
  refine .next (t := (Dur.revoked,false,false)) (o := some (.inl .waiting)) rfl ⟨rfl,rfl⟩ ?_
  refine .next (t := (Dur.quiet,false,true)) (o := some (.inr .completed)) rfl
    ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ ?_
  exact .next (t := (Dur.reclaimedQuiet,true,true)) (o := some (.inl (.joined false)))
    rfl ⟨rfl,rfl⟩ (.here 0 _ _)

-- Relocate only the outstanding revoke bit; normal operations use the same fence.
private def encode : Dur → Dur × Bool
  | .revoked => (.live,true)
  | d => (d,false)
private def decode : Dur × Bool → Dur
  | (.live,true) => .revoked
  | (d,_) => d
private def volatileBase : Source (Dur × Bool) Cmd Reply where
  step s a o t := ∃ u : State, (base true).step (decode s,false,false) a o u ∧ t = encode u.1
  permitted _ _ := True
private def volatileSource : TermSource (Dur × Bool) Cmd Obs Unit :=
  envCrashTermSource ⟨volatileBase, fun s _ => returned (decode s) = true⟩ false

theorem volatile_revoke_allows_orphan_effect :
    TerminalPath volatileSource controller 6 (.fresh,false) (initial true)
      (.done,false) (.reclaim,true,false) ∧ effected .done = true := by
  refine ⟨?_,rfl⟩
  refine .next (t := (Dur.live,false)) (o := some (.inl .spawned)) rfl
    ⟨⟨.live,true,false⟩,⟨rfl,rfl⟩,rfl⟩ ?_
  refine .next (t := (Dur.live,false)) (o := some (.inr .deferred)) rfl
    ⟨⟨.live,false,false⟩,⟨List.mem_cons_self,rfl⟩,rfl⟩ ?_
  refine .next (t := (Dur.live,true)) (o := some (.inl .revoked)) rfl
    ⟨⟨.revoked,true,false⟩,⟨rfl,rfl⟩,rfl⟩ ?_
  refine .next (t := (Dur.live,false)) (o := none) rfl rfl ?_
  refine .next (t := (Dur.live,false)) (o := some (.inl .waiting)) rfl
    ⟨⟨.live,false,false⟩,⟨rfl,rfl⟩,rfl⟩ ?_
  exact .next (t := (Dur.done,false)) (o := some (.inr .completed)) rfl
    ⟨⟨.done,false,true⟩,⟨List.Mem.tail _ List.mem_cons_self,rfl⟩,rfl⟩ (.here 0 _ _)

/-- A revoke reply and a crash on that command give the child the same local
history. Running on the live branch then admits an orphan on the revoked one. -/
theorem blind_child_cannot_respect_hidden_revoke
    (p : Moore ParentCmd (Option ParentObs) M₁) (c : Moore ChildCmd (Option ChildObs) M₂)
    (sched : Moore (Action Bool Unit) Unit Ms) (pm : M₁) (cm : M₂) (sm : Ms)
    (sendRevoke : (projected p c sched).move (pm,cm,sm) = .cont (.inl .revoke))
    (runLive : (projected p c sched).move ((projected p c sched).update (pm,cm,sm) none) =
      .cont (.inr .stepWork)) :
    let blind := projected p c sched
    let unfenced := envCrashTermSource (base false) (false,false)
    TerminalPath unfenced blind 2 (.live,false,false) (pm,cm,sm) (.done,false,true)
      (blind.update (blind.update (pm,cm,sm) none) (some (.inr .completed))) ∧
    TerminalPath unfenced blind 2 (.live,false,false) (pm,cm,sm) (.done,true,true)
      (blind.update (blind.update (pm,cm,sm) (some (.inl .revoked))) (some (.inr .completed))) := by
  let blind := projected p c sched
  have same : blind.move (blind.update (pm,cm,sm) (some (.inl .revoked))) = .cont (.inr .stepWork) := by
    change (projectedTermController p c sched).move (p.update pm none, cm, sched.update sm ()) =
      .cont (.inr .stepWork) at runLive
    change (projectedTermController p c sched).move (p.update pm (some .revoked), cm, sched.update sm ()) =
      .cont (.inr .stepWork)
    cases h : sched.move (sched.update sm ()) with
    | stop d => simp [projectedTermController, h] at runLive
    | cont b =>
      cases b with
      | false => simp [projectedTermController, h] at runLive
      | true => simpa [projectedTermController, h] using runLive
  constructor
  · refine .next (t := (Dur.live,false,false)) (o := none) sendRevoke rfl ?_
    exact .next (t := (Dur.done,false,true)) (o := some (.inr .completed)) runLive
      ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ (.here 0 _ _)
  · refine .next (t := (Dur.revoked,true,false)) (o := some (.inl .revoked)) sendRevoke ⟨rfl,rfl⟩ ?_
    exact .next (t := (Dur.done,true,true)) (o := some (.inr .completed)) same
      ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ (.here 0 _ _)

end Delegation
end SourceOracle
