import Dist

namespace Core3.DA0

inductive World where
  | alive (bit : Bool)
  | spent
  deriving DecidableEq

private def half : NNQ := ⟨1,2,by decide⟩
private def fifth (n : Nat) : NNQ := ⟨n,5,by decide⟩

def prior : Dist World := ⟨[(.alive true,half),(.alive false,half)],by decide⟩

def decay (p : Bool) : World → Dist World
  | .spent => Dist.pure .spent
  | .alive b => if p == b then Dist.pure (.alive b)
      else ⟨[(.alive b,half),(.spent,half)],by cases b <;> decide⟩

def signal : World → Dist Bool
  | .alive true => ⟨[(true,fifth 4),(false,fifth 1)],by decide⟩
  | .alive false => ⟨[(true,fifth 1),(false,fifth 4)],by decide⟩
  | .spent => ⟨[(true,half),(false,half)],by decide⟩

/-- Sample the signal after the world transition, keeping the joint outcome. -/
def instrument (p : Bool) (w : World) : Dist (Bool × World) :=
  (decay p w).bind fun v => (signal v).map fun y => (y,v)

theorem instrument_has_bit (p : Bool) (w : World) (y : Bool) : (y,w) ∈ (instrument p w).support := by
  cases w with
  | spent => cases p <;> cases y <;> decide
  | alive b => cases p <;> cases b <;> cases y <;> decide

def History := List (Bool × Bool)

private def observed (p y : Bool) (w : World) : List (World × NNQ) :=
  (instrument p w).atoms.filterMap fun ((bit,v),q) => if bit == y then some (v,q) else none

/-- Newest event first; the recursive call processes the older events first.
Only the recorded signal is kept; no intermediate division occurs. -/
def historyAtoms : History → List (World × NNQ)
  | [] => prior.atoms
  | (p,y)::h => Dist.bindAtoms (historyAtoms h) (observed p y)

def weight (h : History) (f : World → NNQ) : NNQ := wsum (historyAtoms h) f

def evidence (h : History) : NNQ := weight h (fun _ => NNQ.one)

private theorem observed_alive_true (p y : Bool) :
    World.alive true ∈ Dist.positive (observed p y (.alive true)) := by
  cases p <;> cases y <;> decide

theorem history_alive_true (h : History) : World.alive true ∈ Dist.positive (historyAtoms h) := by
  induction h with
  | nil => decide
  | cons e h ih =>
    obtain ⟨p,y⟩ := e
    exact Dist.mem_positive_bind.mpr ⟨World.alive true,ih,observed_alive_true p y⟩

theorem evidence_positive (h : History) : 0 < (evidence h).num :=
  (Dist.wsum_pos_iff ..).mpr ⟨.alive true,history_alive_true h,by decide⟩

def posterior (h : History) : Dist World := Dist.normalize (historyAtoms h) (evidence_positive h)

def trueBit (b : Bool) : NNQ := if b then NNQ.one else NNQ.zero

def nextTrue (h : History) (p : Bool) : NNQ :=
  let xs := historyAtoms h
  (wsum xs fun w => (instrument p w).expect fun z => trueBit z.1).div
    (wsum xs (fun _ => NNQ.one)) (evidence_positive h)

theorem posterior_expect (h : History) (f : World → NNQ) :
    NNQ.Eq ((posterior h).expect f) ((weight h f).div (evidence h) (evidence_positive h)) :=
  NNQ.eq_trans (Dist.wsum_scale ..) (NNQ.mul_comm ..)

theorem posterior_nextTrue (h : History) (p : Bool) :
    NNQ.Eq ((posterior h).expect fun w => (instrument p w).expect fun z => trueBit z.1)
      (nextTrue h p) := posterior_expect h _

def histA : History := [(true,false),(true,false)]
def histB : History := [(true,false),(false,true)]

def rateA : NNQ := ⟨401,850,by decide⟩
def rateB : NNQ := ⟨359,670,by decide⟩

-- Gate: derive both constants from the prior and instrument, not from a fitted posterior.
theorem next_true_A : NNQ.Eq (nextTrue histA true) rateA := by decide
theorem next_true_B : NNQ.Eq (nextTrue histB true) rateB := by decide
theorem next_true_separates : nextTrue histA true < nextTrue histB true := by decide

end Core3.DA0
