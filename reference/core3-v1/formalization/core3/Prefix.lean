import Spine

namespace Core3
universe u v w

abbrev Policy (G : Arena.{u,v,w}) := List G.Obs → G.Cmd

/-- A concrete finite path records each observation together with its actual successor. -/
inductive Trace (G : Arena.{u,v,w}) (p : Policy G) (s : G.State) :
    List (G.Obs × G.State) → G.State → Prop
  | nil : Trace G p s [] s
  | snoc {h t o t'} : Trace G p s h t →
      G.step t (p (h.map Prod.fst)) o t' → Trace G p s (h ++ [(o,t')]) t'

/-- Reachability forgets hidden states but not the observation history. -/
def Path (G : Arena.{u,v,w}) (p : Policy G) (s : G.State)
    (os : List G.Obs) (t : G.State) : Prop :=
  ∃ h, Trace G p s h t ∧ h.map Prod.fst = os

def SafeFrom (G : Arena.{u,v,w}) (p : Policy G) (s : G.State) : Prop :=
  ∀ os t, Path G p s os t → G.Ready t (p os)

end Core3
