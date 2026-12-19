import BoundedSynthesize
import SynthesisExamples

namespace SourceOracle.Synthesis.Examples

/-- `n` total states: zero launches into any positive world below `n`;
thereafter only the command naming the current world is permitted. -/
def nLaunch (n : Nat) (reveal : Bool) : Enumeration Nat Nat Nat where
  successors s _ :=
    let report := fun t => if reveal then t else 0
    if s = 0 then (List.range n).filterMap (fun t => if t = 0 then none else some (report t,t))
    else [(report s,s)]
  permitted s a := s == 0 || s == a

private def baselineRun [DecidableEq S] [DecidableEq O] (e : Enumeration S A O)
    (states : List S) (cmds : List A) : Nat → List (List S) → Nat × Nat
  | 0, W => (W.length,0)
  | n+1, W =>
    let next := gfpStep (fun V B => cmds.any (moveOK e states V B)) W
    if next.length == W.length then (W.length,1)
    else let (size,passes) := baselineRun e states cmds n next; (size,passes+1)

private def ceilingRun [DecidableEq S] [DecidableEq O] (e : Enumeration S A O)
    (states : List S) (cmds : List A) : Nat → List (List S) → Nat × Nat × Nat
  | 0, ac => (ac.length,0,ac.length)
  | n+1, ac =>
    let next := Antichain.step e states cmds ac
    if Antichain.coveredBy ac next then (ac.length,1,max ac.length next.length)
    else let (size,passes,peak) := ceilingRun e states cmds n next
         (size,passes+1,max ac.length peak)

private def metrics [DecidableEq S] (e : Enumeration S A O) (initial : List S)
    (r : Option (Result S A O)) : Option (Bool × Nat × Nat) :=
  r.map fun p => (certifyInitial e p.ctl p.cert initial p.b0, p.reachable.length, p.cert.length)

private def scaling [DecidableEq S] [DecidableEq O] (e : Enumeration S A O)
    (states : List S) (cmds : List A) (initial : List S) :=
  let W := allNonemptyBeliefs states
  (W.length,
    baselineRun e states cmds W.length W,
    ceilingRun e states cmds (2 ^ states.dedup.length) (Antichain.pruneMax [states]),
    metrics e initial (synthesize e states cmds initial),
    metrics e initial (Antichain.solve e states cmds initial))

-- Candidate beliefs; (winner count, passes); (maxima, passes, peak at pass
-- boundaries); then each solver's optional (accepted, modes, pairs).
#eval scaling (bitPlant id) bitStates bitCmds [none]
#eval scaling (bitPlant (fun _ => false)) bitStates bitCmds [none]
#eval ([4,6,8].map fun n => [true,false].map fun reveal =>
  scaling (nLaunch n reveal) (List.range n) (List.range n) [0])

theorem ceiling_bit_separation :
    metrics (bitPlant id) [none] (Antichain.solve (bitPlant id) bitStates bitCmds [none]) =
      some (true,2,4) ∧
    (Antichain.solve (bitPlant (fun _ => false)) bitStates bitCmds [none]).isSome = false := by decide

private def silentLoops : Enumeration Bool Unit Unit where
  permitted _ _ := true
  successors s _ := [((),s)]

theorem singleton_preservation_not_revelation :
    sizePreserving silentLoops [false,true] [()] 1 = true ∧
    obsCellBound silentLoops [false,true] [()] 1 = false := by decide

theorem bounded_bit_entrance :
    let e := bitPlant id
    let init : List BitState := [none,some false]
    obsCellBound e bitStates bitCmds 1 = true ∧
      (boundedSynthesize e bitStates bitCmds 1 init).isSome = false ∧
      ((metrics e init (cellSynthesize e bitStates bitCmds 1 init)).map Prod.fst) = some true := by decide

end SourceOracle.Synthesis.Examples
