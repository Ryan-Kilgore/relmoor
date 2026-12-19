import DA0
import DA0Prediction
import Segala

namespace Core3.DA0
open SourceOracle

/-- A settled reply, or a completion port with the target before adding its score delta. -/
private def rawCase : DA0State → DA0Cmd → (DA0Obs × DA0State) ⊕ (Bool × DA0State)
  | ⟨x,none,k+1⟩, .arrival p => .inl (.admitted,⟨x,some p,k+1⟩)
  | s@⟨_,some _,_+1⟩, .arrival _ => .inl (.refused,s)
  | s@⟨_,_,0⟩, .arrival _ => .inl (.blocked,s)
  | s@⟨_,none,_⟩, .service => .inl (.noPending,s)
  | s@⟨_,some _,0⟩, .service => .inl (.blocked,s)
  | ⟨x,some p,k+1⟩, .service => .inr (p,⟨x,none,k⟩)
  | s@⟨_,_,0⟩, .finish _ => .inl (.blocked,s)
  | ⟨x,none,k+1⟩, .finish p => .inr (p,⟨x,none,k⟩)
  | s@⟨_,some _,1⟩, .finish _ => .inl (.blocked,s)
  | ⟨x,some q,k+2⟩, .finish p => .inr (p,⟨x,some q,k+1⟩)
  | s, .query => .inl (.answer (recommends s.score),s)

private def complete (p : Bool) (t : DA0State) (y : Bool) : DA0Obs × DA0State :=
  (.completed p y, { t with score := t.score + scoreDelta p y })

private def outcome (s : DA0State) (a : DA0Cmd) (y : Bool) : DA0Obs × DA0State :=
  match rawCase s a with
  | .inl z => z
  | .inr (p,t) => complete p t y

private theorem outcome_sound (s : DA0State) (a : DA0Cmd) (y : Bool) :
    da0Step s a (outcome s a y).1 (outcome s a y).2 := by
  obtain ⟨x,slot,k⟩ := s
  cases a <;> cases slot <;> cases k <;>
    first | constructor | (rename_i k; cases k <;> constructor)

private theorem outcome_complete {s a o t} (h : da0Step s a o t) : ∃ y, outcome s a y = (o,t) := by
  cases h with
  | blockArrival _ slot _ | blockFinish _ slot _ => cases slot <;> exact ⟨false,rfl⟩
  | emptyService _ k => cases k <;> exact ⟨false,rfl⟩
  | query s =>
    obtain ⟨x,slot,k⟩ := s
    cases slot <;> cases k <;> exact ⟨false,rfl⟩
  | service _ _ _ y | finishEmpty _ _ _ y | finishOccupied _ _ _ _ y => exact ⟨y,rfl⟩
  | _ => exact ⟨false,rfl⟩

private def withWorld (w : World) (z : DA0Obs × DA0State) : DA0Obs × (World × DA0State) :=
  (z.1,w,z.2)

/-- Blocked/refused/empty requests have their raw replies but do not sample or change the world. -/
def da0Kernel (w : World) (s : DA0State) (a : DA0Cmd) : Dist (DA0Obs × (World × DA0State)) :=
  match rawCase s a with
  | .inl z => Dist.pure (withWorld w z)
  | .inr (p,t) => (instrument p w).map fun (y,v) => withWorld v (complete p t y)

def da0Segala : SegalaEnum (World × DA0State) DA0Cmd DA0Obs Bool where
  branches s a := [da0Kernel s.1 s.2 a]
  permitted s a := da0Enum.permitted s.2 a
  terminal s d := da0Enum.terminal s.2 d

def worldSource : TermSource (World × DA0State) DA0Cmd DA0Obs Bool where
  step s a o t := (o,t) ∈ (da0Kernel s.1 s.2 a).support
  permitted s a := da0Permitted s.2 a
  terminal s d := da0Terminal s.2 d

theorem worldCorresponds : TermCorresponds worldSource da0Segala.toTermEnum := by
  refine ⟨⟨?_, fun s a => da0Corresponds.1.2 s.2 a⟩, fun s d => da0Corresponds.2 s.2 d⟩
  intro s a o t
  change (o,t) ∈ (da0Kernel s.1 s.2 a).support ++ [] ↔ _
  rw [List.append_nil]
  rfl

/-- Erasing the hidden endpoint recovers exactly the old raw I/O relation for every hidden start. -/
theorem kernel_projects (w : World) (s : DA0State) (a : DA0Cmd) (o : DA0Obs) (t : DA0State) :
    (∃ v, (o,v,t) ∈ (da0Kernel w s a).support) ↔ da0Step s a o t := by
  constructor
  · rintro ⟨v,h⟩
    unfold da0Kernel at h
    cases hc : rawCase s a with
    | inl z =>
      rw [hc] at h
      rcases z with ⟨obs,target⟩
      have he := Dist.mem_support_pure.mp h
      cases he
      simpa only [outcome,hc] using outcome_sound s a false
    | inr c =>
      rcases c with ⟨p,target⟩
      rw [hc] at h
      obtain ⟨⟨y,u⟩,_,he⟩ := Dist.mem_support_map.mp h
      cases he
      simpa only [outcome,hc,withWorld] using outcome_sound s a y
  · intro h
    obtain ⟨y,he⟩ := outcome_complete h
    unfold da0Kernel
    unfold outcome at he
    cases hc : rawCase s a with
    | inl z =>
      have he' : z = (o,t) := by simpa only [hc] using he
      subst z
      exact ⟨w,Dist.mem_support_pure.mpr rfl⟩
    | inr c =>
      rcases c with ⟨p,target⟩
      rw [hc] at he
      exact ⟨w,Dist.mem_support_map.mpr ⟨(y,w),instrument_has_bit p w y,congrArg (withWorld w) he⟩⟩

end Core3.DA0
