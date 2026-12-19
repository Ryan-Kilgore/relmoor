import FlagVector
import ProgressSynthesize
import Simulation

namespace SourceOracle.Contracts.Fence
open Core3 (Bisim StepTrace graph Moore)
open Synthesis Synthesis.Terminal

/-- One authoritative resource. An act uses the designated holder's stored slot;
raw generations, copies of earlier slots, and external tokens are not inputs. -/
structure FenceConcrete (h : Nat) where
  cur : Nat
  tok : Fin h → Option Nat

structure FenceAbstract (h : Nat) where
  live : Fin h → Bool

instance : DecidableEq (FenceAbstract h) := fun s t =>
  match FlagVector.decEq h s.live t.live with
  | isTrue eq => isTrue (by cases s; cases t; cases eq; rfl)
  | isFalse ne => isFalse (fun eq => ne (congrArg FenceAbstract.live eq))

inductive Command (h : Nat) where
  | acquire (i : Fin h)
  | act (i : Fin h)
  deriving DecidableEq, Repr

inductive Obs where
  | acquired | accepted | stale
  deriving DecidableEq, Repr

def valid (s : FenceConcrete h) : Prop := ∀ j g, s.tok j = some g → g ≤ s.cur

def initial (h : Nat) : FenceConcrete h := ⟨0,fun _ => none⟩

def acquire (s : FenceConcrete h) (i : Fin h) : FenceConcrete h :=
  ⟨s.cur+1,fun j => if j.val = i.val then some (s.cur+1) else s.tok j⟩

def concreteRow (s : FenceConcrete h) : Command h → Obs × FenceConcrete h
  | .acquire i => (.acquired,acquire s i)
  | .act i => (if s.tok i = some s.cur then .accepted else .stale,s)

def fenceProj (s : FenceConcrete h) : FenceAbstract h :=
  ⟨fun i => decide (s.tok i = some s.cur)⟩

def only (i : Fin h) : FenceAbstract h := ⟨fun j => decide (j.val = i.val)⟩

def abstractRow (s : FenceAbstract h) : Command h → Obs × FenceAbstract h
  | .acquire i => (.acquired,only i)
  | .act i => (if s.live i then .accepted else .stale,s)

/-- All commands are allowed. In particular an unauthorized act is a ready
request with an explicit rejection, not a permitted effect or a deadlock. -/
def concreteSource (h : Nat) : TermSource (FenceConcrete h) (Command h) Obs (Fin h) :=
  ⟨⟨graph concreteRow,fun _ _ => True⟩,fun s i => s.tok i = some s.cur⟩

def abstractSource (h : Nat) : TermSource (FenceAbstract h) (Command h) Obs (Fin h) :=
  ⟨⟨graph abstractRow,fun _ _ => True⟩,fun s i => s.live i = true⟩

def table (h : Nat) : TermEnum (FenceAbstract h) (Command h) Obs (Fin h) :=
  ⟨⟨fun s a => [abstractRow s a],fun _ _ => true⟩,FenceAbstract.live⟩

theorem corresponds (h : Nat) : TermCorresponds (abstractSource h) (table h) :=
  ⟨⟨fun _ _ _ _ => List.mem_singleton.trans eq_comm, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩,
   fun _ _ => Iff.rfl⟩

theorem valid_initial (h : Nat) : valid (initial h) := by
  intro j g impossible
  cases impossible

theorem valid_step {s : FenceConcrete h} (v : valid s) (a : Command h) : valid (concreteRow s a).2 := by
  cases a with
  | act => exact v
  | acquire i =>
    intro j g tok
    by_cases e : j.val = i.val
    · have eq : s.cur + 1 = g := by simpa [concreteRow,acquire,e] using tok
      exact eq ▸ Nat.le_refl _
    · exact Nat.le_trans (v j g (by simpa [concreteRow,acquire,e] using tok)) (Nat.le_succ _)

private theorem acquire_projects {s : FenceConcrete h} (v : valid s) (i : Fin h) :
    fenceProj (acquire s i) = only i := by
  apply congrArg FenceAbstract.mk
  funext j
  by_cases e : j.val = i.val
  · simp [acquire,e]
  · have old : s.tok j ≠ some (s.cur + 1) := fun tok => Nat.not_succ_le_self _ (v j _ tok)
    simp [acquire,e,old]

theorem project_row {s : FenceConcrete h} (v : valid s) (a : Command h) :
    Prod.map id fenceProj (concreteRow s a) = abstractRow (fenceProj s) a := by
  cases a with
  | acquire i => simp [concreteRow,abstractRow,acquire_projects v i]
  | act i => by_cases e : s.tok i = some s.cur <;> simp [concreteRow,abstractRow,fenceProj,e]

def fenceRel (h : Nat) : SetRel (FenceConcrete h) (FenceAbstract h) :=
  {p | valid p.1 ∧ fenceProj p.1 = p.2}

theorem fence_quotient_exact (h : Nat) :
    Bisim (concreteSource h).step (abstractSource h).step valid (fun _ => True) (fenceRel h) := by
  refine ⟨fun hr => ⟨hr.1,trivial⟩,?_,?_⟩
  · intro s t a o u hr edge
    obtain ⟨v,eq⟩ : valid s ∧ fenceProj s = t := hr
    subst t
    change concreteRow s a = (o,u) at edge
    refine ⟨fenceProj u, ?_, ?_⟩
    · change abstractRow (fenceProj s) a = (o,fenceProj u)
      rw [← project_row v a,edge]
      rfl
    · have et : (concreteRow s a).2 = u := congrArg Prod.snd edge
      exact ⟨et ▸ valid_step v a,rfl⟩
  · intro s t a o u hr edge
    obtain ⟨v,eq⟩ : valid s ∧ fenceProj s = t := hr
    subst t
    change abstractRow (fenceProj s) a = (o,u) at edge
    have eq := (project_row v a).trans edge
    have obs : (concreteRow s a).1 = o := congrArg Prod.fst eq
    have next : fenceProj (concreteRow s a).2 = u := congrArg Prod.snd eq
    exact ⟨(concreteRow s a).2, Prod.ext obs rfl, valid_step v a,next⟩

theorem fence_permission_exact {s : FenceConcrete h} {t : FenceAbstract h} (_ : (s,t) ∈ fenceRel h)
    (a : Command h) : (concreteSource h).permitted s a ↔ (abstractSource h).permitted t a := Iff.rfl

theorem fence_truth_exact {s : FenceConcrete h} {t : FenceAbstract h} (hr : (s,t) ∈ fenceRel h)
    (i : Fin h) : (concreteSource h).terminal s i ↔ (abstractSource h).terminal t i := by
  obtain ⟨_,eq⟩ : valid s ∧ fenceProj s = t := hr
  subst t
  change s.tok i = some s.cur ↔ decide (s.tok i = some s.cur) = true
  exact decide_eq_true_iff.symm

theorem fence_progress_lifts {s : FenceConcrete h} (v : valid s)
    {ctl : Moore (Action (Command h) (Fin h)) Obs M} {k m}
    (progress : ReachesStop (abstractSource h) ctl k (fenceProj s) m) :
    ReachesStop (concreteSource h) ctl k s m := by
  generalize eq : fenceProj s = t at progress
  induction progress generalizing s with
  | stop move truth => exact .stop move ((fence_truth_exact ⟨v,eq⟩ _).mpr truth)
  | @cont _ t _ a move _ _ ih =>
    refine .cont move ⟨trivial,(concreteRow s a).1,(concreteRow s a).2,(Prod.eta _).symm⟩ ?_
    intro o u edge
    obtain ⟨p,ep,rel⟩ := (fence_quotient_exact h).forth (show (s,t) ∈ fenceRel h from ⟨v,eq⟩) edge
    exact ih o p ep rel.1 rel.2

/-- Every bit table is a quotient state on the full monotone domain, not
necessarily reachable from the all-empty start. -/
theorem fenceProj_surjective (t : FenceAbstract h) : ∃ s, (s,t) ∈ fenceRel h := by
  refine ⟨⟨0,fun i => if t.live i then some 0 else none⟩, ?_, ?_⟩
  · intro i g eq
    cases hb : t.live i <;> simp [hb] at eq
    exact eq ▸ Nat.le_refl 0
  · cases t with
    | mk live =>
      apply congrArg FenceAbstract.mk
      funext i
      cases hb : live i <;> simp [hb]

def states (h : Nat) : List (FenceAbstract h) := (FlagVector.all h).map FenceAbstract.mk

theorem states_complete (s : FenceAbstract h) : s ∈ states h := by
  cases s with | mk live => exact List.mem_map.mpr ⟨live,FlagVector.complete live,rfl⟩

theorem states_length (h : Nat) : (states h).length = 2^h := by
  rw [states,List.length_map,FlagVector.length_all]

theorem states_nodup (h : Nat) : (states h).Nodup :=
  List.pairwise_map.mpr ((FlagVector.nodup_all h).imp fun neq eq => neq (congrArg FenceAbstract.live eq))

def commands (h : Nat) : List (Command h) :=
  (List.finRange h).map .acquire ++ (List.finRange h).map .act

theorem commands_complete (a : Command h) : a ∈ commands h := by
  cases a with
  | acquire i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  | act i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem closed (h : Nat) (menu : List (Command h)) : ClosedStates (table h).toEnumeration (states h) menu :=
  fun _ _ _ _ p _ => states_complete p.2

theorem accepted_iff_current (s : FenceConcrete h) (i : Fin h) :
    (concreteRow s (.act i)).1 = .accepted ↔ s.tok i = some s.cur := by
  by_cases e : s.tok i = some s.cur <;> simp [concreteRow,e]

def uniqueHolder (s : FenceConcrete h) : Prop :=
  ∀ i j, s.tok i = some s.cur → s.tok j = some s.cur → i = j

private theorem unique_after_acquire {s : FenceConcrete h} (v : valid s) (i : Fin h) :
    uniqueHolder (acquire s i) := by
  have freshOnly (j : Fin h) (tok : (acquire s i).tok j = some (acquire s i).cur) : j = i := by
    by_cases e : j.val = i.val
    · exact Fin.ext e
    · exact False.elim (Nat.not_succ_le_self _ (v j _ (by simpa [acquire,e] using tok)))
  intro j k hj hk
  exact (freshOnly j hj).trans (freshOnly k hk).symm

theorem trace_valid_unique {s t : FenceConcrete h} {word}
    (path : StepTrace (concreteSource h).step s word t) (v : valid s) (u : uniqueHolder s) :
    valid t ∧ uniqueHolder t := by
  induction path with
  | nil => exact ⟨v,u⟩
  | @cons s s' _ a o _ edge _ ih =>
    change concreteRow s a = (o,s') at edge
    have eq : (concreteRow s a).2 = s' := congrArg Prod.snd edge
    apply ih (eq ▸ valid_step v a)
    rw [← eq]
    cases a with
    | act => exact u
    | acquire i => exact unique_after_acquire v i

theorem from_empty_unique {t : FenceConcrete h} {word}
    (path : StepTrace (concreteSource h).step (initial h) word t) : uniqueHolder t :=
  (trace_valid_unique path (valid_initial h) (fun _ _ bad _ => by cases bad)).2

def unfencedRow (s : FenceConcrete h) : Command h → Obs × FenceConcrete h
  | .acquire i => (.acquired,acquire s i)
  | .act i => (if (s.tok i).isSome then .accepted else .stale,s)

private def old : Fin 2 := 0
private def current : Fin 2 := 1
private def replaced := acquire (acquire (initial 2) old) current

/-- Both acts occur after replacement. Only the current holder's effect is legal. -/
theorem unfenced_countermodel :
    StepTrace (graph unfencedRow) (initial 2)
      [(.acquire old,.acquired),(.acquire current,.acquired),(.act old,.accepted),(.act current,.accepted)]
      replaced ∧
    StepTrace (concreteSource 2).step (initial 2)
      [(.acquire old,.acquired),(.acquire current,.acquired),(.act old,.stale),(.act current,.accepted)]
      replaced :=
  ⟨.cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil _)))),
   .cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil _))))⟩

/-- Read the active-holder report from an uncertain one-holder launch using
only act requests, so the solver cannot change authority to force agreement. -/
def probe (h : Nat) := AntichainProgress.solve (table h) (states h)
  ((List.finRange h).map Command.act) (List.finRange h) ((List.finRange h).map only)

private def summary (h : Nat) := ((states h).length, (probe h).map fun r =>
  (certifyRankInitial (table h) r.ctl r.cert r.rank ((List.finRange h).map only) r.b0,
    r.rank r.b0,r.reachable.length))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem probes_accepted :
    (summary 2).2.map (fun (ok,k,_) => (ok,k)) = some (true,1) ∧
    (summary 3).2.map (fun (ok,k,_) => (ok,k)) = some (true,2) := by decide +kernel

private theorem probe_progress {h k : Nat} (pass : (summary h).2.map
    (fun (ok,n,_) => (ok,n)) = some (true,k)) :
    ∃ r, probe h = some r ∧ ∀ s : FenceConcrete h, valid s →
      fenceProj s ∈ (List.finRange h).map only →
      ReachesStop (concreteSource h) r.ctl k s r.b0 := by
  unfold summary at pass
  cases e : probe h with
  | none => simp [e] at pass
  | some r =>
    simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pass
    exact ⟨r,rfl,fun s v hs => fence_progress_lifts v
      (pass.2 ▸ certifyRankInitial_sound (corresponds h) pass.1 (fenceProj s) hs)⟩

theorem probe2_reachesStop :
    ∃ r, probe 2 = some r ∧ ∀ s : FenceConcrete 2, valid s →
      fenceProj s ∈ (List.finRange 2).map only →
      ReachesStop (concreteSource 2) r.ctl 1 s r.b0 :=
  probe_progress probes_accepted.1

theorem probe3_reachesStop :
    ∃ r, probe 3 = some r ∧ ∀ s : FenceConcrete 3, valid s →
      fenceProj s ∈ (List.finRange 3).map only →
      ReachesStop (concreteSource 3) r.ctl 2 s r.b0 :=
  probe_progress probes_accepted.2

#eval summary 2
#eval summary 3

end SourceOracle.Contracts.Fence
