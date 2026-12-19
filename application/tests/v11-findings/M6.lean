import RetentionWindowExamples
import Core3FindingValue

namespace Core3FindingM6

open SourceOracle SourceOracle.Contracts.RetentionWindow

private abbrev Event := Command Nat × Option Reply
private abbrev Word := List Event

private def params : List (Nat × Nat × Nat) := [(1,0,1),(2,1,3),(2,1,4)]
private def cap (h : Nat) := h + 3
private def gen (n : Nat) := List.range (n + 2)
private def requests (g : Nat) : List (Command Nat) := [.begin g,.cancel g,.emit g,.probe g]
private def commands (n : Nat) : List (Command Nat) := .advance :: (gen n).flatMap requests
private def label (mode : String) (h d m : Nat) := s!"{mode}-{h}-{d}-{m}"

private def statusName : SlotStatus → String
  | .fresh => "fresh"
  | .cancelled => "cancelled"
  | .processed => "processed"

private def replyName : Option Reply → String
  | none => "none"
  | some .advanced => "advanced"
  | some .first => "first"
  | some .duplicate => "duplicate"
  | some .blockedCancelled => "blockedCancelled"
  | some .cancelled => "cancelled"
  | some .tooLate => "tooLate"
  | some .emitted => "emitted"
  | some .noPermit => "noPermit"
  | some .stale => "stale"
  | some (.probeStatus none) => "probeStatus none"
  | some (.probeStatus (some status)) => "probeStatus " ++ statusName status

private def statusCode : SlotStatus → Nat
  | .fresh => 0
  | .cancelled => 1
  | .processed => 2

private def replyCode : Option Reply → Nat
  | none => 0
  | some .advanced => 1
  | some .first => 2
  | some .duplicate => 3
  | some .blockedCancelled => 4
  | some .cancelled => 5
  | some .tooLate => 6
  | some .emitted => 7
  | some .noPermit => 8
  | some .stale => 9
  | some (.probeStatus none) => 10
  | some (.probeStatus (some status)) => 11 + statusCode status

private def bit (p : Bool) : Nat := if p then 1 else 0

private def commandCode : Command Nat → Nat
  | .advance => 0
  | .begin g => 1 + 4*g
  | .cancel g => 2 + 4*g
  | .emit g => 3 + 4*g
  | .probe g => 4 + 4*g

private def edgeCode (radix src cmd reply dst : Nat) :=
  ((src * 32 + cmd) * 14 + reply) * radix + dst

private def radix (h m : Nat) := (cap h + 1) * m * 6^h

private def plantKey {h : Nat} (s : Plant h) : Nat :=
  (List.range (cap h)).foldl (fun acc g =>
    acc * 12 + statusCode (s.1.status g) * 4 + bit (s.2 g) * 2 + s.1.emissions g) s.1.epoch

private def modelKey {h m : Nat} (epoch : Nat) (s : Model h m) : Nat :=
  (List.finRange h).foldl (fun acc i => acc * 6 + statusCode (s.1.2 i) * 2 + bit (s.2 i))
    (epoch * m + s.1.1.val)

private def projectKey {h m : Nat} (pos : 0 < m) (s : Plant h) : Nat :=
  modelKey s.1.epoch (project m pos s)

private def plantRows {h : Nat} (d : Nat) (s : Plant h) (a : Command Nat) :
    List (Option Reply × Plant h) :=
  match plantStep h d s a with
  | none => []
  | some (o,t) => [(none,(s.1,fun _ => false)),(some o,t)]

private theorem plantRows_sound {h d : Nat} {s t : Plant h} {a : Command Nat} {o : Option Reply}
    (edge : (o,t) ∈ plantRows d s a) : (plantSource h d).permitted s a ∧ (plantSource h d).step s a o t := by
  cases e : plantStep h d s a with
  | none => simp [plantRows,e] at edge
  | some row =>
    obtain ⟨r,u⟩ := row
    simp only [plantRows,e,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
    refine ⟨?_,?_⟩
    · change (plantStep h d s a).isSome = true
      rw [e]; rfl
    · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact e

private instance (h d n g : Nat) : Decidable (Admitted h d n g) :=
  inferInstanceAs (Decidable (g < n ∧ age n g < h + d))
private instance (h n g : Nat) : Decidable (Live h n g) :=
  inferInstanceAs (Decidable (g < n ∧ n ≤ g + h))
private instance (s : Plant h) (g : Nat) : Decidable (plantTruth s (g,.processed)) :=
  inferInstanceAs (Decidable (s.1.status g = .processed))
private instance (s : Plant h) (g : Nat) : Decidable (plantTruth s (g,.unprocessed)) :=
  inferInstanceAs (Decidable (s.1.status g ≠ .processed))
private instance (s : Plant h) (g : Nat) : Decidable (plantTruth s (g,.evictedUnknown)) :=
  inferInstanceAs (Decidable (g+h < s.1.epoch))

private def offered {h : Nat} (d n : Nat) : Command Nat → Bool
  | .advance => true
  | .begin g | .cancel g | .emit g | .probe g => decide (Admitted h d n g)

private def modelRows {h m : Nat} (d : Nat) (pos : 0 < m) (allowAlias : Bool)
    (epoch : Nat) (s : Model h m) (a : Command Nat) : List (Option Reply × (Nat × Model h m)) :=
  let encoded := encode m pos a
  let en := (table h d m).toEnumeration
  if (offered (h := h) d epoch a || (allowAlias && epoch == h + 2 && decide (a = .probe 0))) && en.permitted s encoded then
    (en.successors s encoded).map fun (o,t) => (o,(if decide (o = some .advanced) then epoch + 1 else epoch,t))
  else []

private def uniqueSorted (rows : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  for n in rows.qsort (· < ·) do
    if out.back? != some n then out := out.push n
  return out

/-- Mark physical carriers when enqueued. A metadata-free state key is safe here:
    offered commands and all future rows are functions of the retained carrier. -/
private def explore {S : Type} (bound : Nat) (key : S → Nat) (start : S)
    (epoch : S → Nat) (limit : Nat) (alphabet : S → List (Command Nat))
    (rows : S → Command Nat → List (Option Reply × S)) : Array S × Array (S × Event × S) := Id.run do
  let mut seen := (Array.replicate bound false).set! (key start) true
  let mut states := #[start]
  let mut edges := #[]
  let mut cursor := 0
  for _ in [:bound] do
    if let some s := states[cursor]? then
      cursor := cursor + 1
      for a in alphabet s do
        for (o,t) in rows s a do
          if epoch t ≤ limit then
            edges := edges.push (s,(a,o),t)
            let id := key t
            if !seen[id]! then
              seen := seen.set! id true
              states := states.push t
    else
      break
  return (states,edges)

private def plantGraph {h : Nat} (d : Nat) (start : Plant h) :=
  explore ((cap h + 1) * 12^(cap h)) plantKey start (fun s => s.1.epoch) (cap h)
    (fun s => commands s.1.epoch) (plantRows d)

private def modularGraph {h m : Nat} (d : Nat) (pos : 0 < m) (allowAlias := false) :=
  explore (radix h m) (fun s : Nat × Model h m => modelKey s.1 s.2)
    (h,project m pos (startPlant h)) Prod.fst (cap h) (fun s => commands s.1)
    (fun (n,s) => modelRows d pos allowAlias n s)

private def pack {S : Type} (radix : Nat) (key : S → Nat) (edges : Array (S × Event × S)) : Array Nat :=
  uniqueSorted (edges.map fun (s,(a,o),t) => edgeCode radix (key s) (commandCode a) (replyCode o) (key t))

private def plantPairs {h m : Nat} (pos : 0 < m) (edges : Array (Plant h × Event × Plant h)) :=
  pack (radix h m) (projectKey pos) edges

private def modelPairs {h m : Nat} (d : Nat) (pos : 0 < m) (allowAlias := false) :=
  pack (radix h m) (fun s : Nat × Model h m => modelKey s.1 s.2) (modularGraph d pos allowAlias).2

private def graph10 := plantGraph 0 (startPlant 1)
private def graph21 := plantGraph 1 (startPlant 2)
private def pairs101 := plantPairs (m := 1) (by decide) graph10.2
private def pairs212 := plantPairs (m := 2) (by decide) graph21.2
private def pairs213 := plantPairs (m := 3) (by decide) graph21.2
private def pairs214 := plantPairs (m := 4) (by decide) graph21.2
private def model101 := modelPairs (h := 1) 0 (m := 1) (by decide)
private def model212 := modelPairs (h := 2) 1 (m := 2) (by decide)
private def model213 := modelPairs (h := 2) 1 (m := 3) (by decide)
private def model214 := modelPairs (h := 2) 1 (m := 4) (by decide)
private def alias213 := modelPairs (h := 2) 1 (m := 3) (by decide) true

private def uStart : UnfencedState := ⟨1,false,false,[]⟩
private def uAttributionRadix : Nat := 7^4
private def uRadix : Nat := 20 * uAttributionRadix

private def uKey (s : UnfencedState) : Nat :=
  (s.epoch * 4 + bit s.seen * 2 + bit s.permit) * uAttributionRadix +
    s.attributed.foldl (fun acc g => 7 * acc + g + 1) 0

private def uRows (s : UnfencedState) : Command Nat → List (Option Reply × UnfencedState)
  | .advance => one .advance
  | .begin 0 => one .beginCurrent
  | .emit g => one (.emitClaimed g)
  | _ => []
where
  one (a : UnfencedCommand) := let (o,t) := unfencedStep s a; [(some o,t)]

private def uGraph := explore uRadix uKey uStart (·.epoch) 4
  (fun s => .advance :: .begin 0 :: (gen s.epoch).map Command.emit) uRows

/-- Identical mixed-radix packing on the DOT side retains each paired edge,
    independent of metadata and TLC state numbering. All arrays are sorted and unique. -/
def paired : List (String × FindingValue) := [
  ("plant-1-0-1",FindingValue.encode pairs101), ("modular-1-0-1",FindingValue.encode model101),
  ("plant-2-1-3",FindingValue.encode pairs213), ("modular-2-1-3",FindingValue.encode model213),
  ("plant-2-1-4",FindingValue.encode pairs214), ("modular-2-1-4",FindingValue.encode model214),
  ("plant-2-1-2",FindingValue.encode pairs212), ("modular-2-1-2",FindingValue.encode model212),
  ("alias-2-1-3",FindingValue.encode alias213), ("unfenced-1-0-1",FindingValue.encode (pack uRadix uKey uGraph.2))]

private abbrev Script := List (Command Nat × Bool)
private abbrev Trace (S : Type) := List (Option Reply × S)
private def normals (commands : List (Command Nat)) : Script := commands.map fun a => (a,false)

private def sample {S : Type} (rows : S → Command Nat → List (Option Reply × S))
    (s : S) : Script → Option (Trace S)
  | [] => some []
  | (a,crash) :: rest => do
    let (o,t) ← (rows s a).find? fun row => row.1.isNone == crash
    let tail ← sample rows t rest
    return (o,t) :: tail

private def pSample {h : Nat} (d : Nat) (s : Plant h) := sample (plantRows d) s
private def mSample {h m : Nat} (d : Nat) (pos : 0 < m) (s : Plant h)
    (script : Script) (allowAlias := false) :=
  sample (fun (n,t) => modelRows d pos allowAlias n t) (s.1.epoch,project m pos s) script

private def obs {S : Type} (trace : Trace S) := trace.map fun row => replyName row.1
private def atState {S : Type} (rows : Trace S) (index : Nat) : Option S :=
  rows[index]?.map Prod.snd
private def lastState {S : Type} (trace : Trace S) : Option S := trace.getLast?.map Prod.snd
private def obj := FindingValue.obj
private def fields (xs : List (String × FindingValue)) : Option FindingValue := some (obj xs)

private def permitted {h : Nat} (d : Nat) (s : Plant h) (a : Command Nat) :=
  (plantStep h d s a).isSome

private def ageClass (h d n g : Nat) : Nat :=
  if n ≤ g then 3 else if age n g < h then 0 else if age n g < h+d then 1 else 2

private def classes {h : Nat} (d : Nat) (states : Array (Plant h)) : List Bool :=
  (List.range 4).map fun k => states.any fun s => (gen s.1.epoch).any fun g => ageClass h d s.1.epoch g == k

private def well {h : Nat} (states : Array (Plant h)) := states.all fun s =>
  decide (h ≤ s.1.epoch) && (gen s.1.epoch).all fun g =>
    if s.1.epoch ≤ g then decide (s.1.status g = .fresh) && !s.2 g && s.1.emissions g == 0 else true

private def liveCheck {h : Nat} (states : Array (Plant h)) := states.all fun s =>
  (gen s.1.epoch).all fun g => decide (Live h s.1.epoch g) ==
    decide (g < s.1.epoch ∧ age s.1.epoch g < h)

private def permissionCheck {h : Nat} (d : Nat) (states : Array (Plant h)) := states.all fun s =>
  (commands s.1.epoch).all fun a => permitted d s a == offered (h := h) d s.1.epoch a

private def liveOffer := obj [
  ("params",FindingValue.encode (params.map fun (h,d,m) => [h,d,m])),
  ("classes",FindingValue.encode [classes 0 graph10.1,classes 1 graph21.1,classes 1 graph21.1]),
  ("liveExact",FindingValue.encode (liveCheck graph10.1 && liveCheck graph21.1)),
  ("futureFresh",FindingValue.encode (well graph10.1 && well graph21.1)),
  ("permissionExact",FindingValue.encode (permissionCheck 0 graph10.1 && permissionCheck 1 graph21.1)),
  ("advanceAtCap",FindingValue.encode (graph21.1.any fun s => s.1.epoch == cap 2 && permitted 1 s .advance))]

private def crashPairs (radix : Nat) (edges : Array Nat) :=
  let available := uniqueSorted (edges.map fun i => i / radix / 14)
  let crashes := uniqueSorted ((edges.filter fun i => i / radix % 14 == 0).map fun i => i / radix / 14)
  available == crashes

private def refinementScript : Script := normals [.begin 0,.advance,.probe 0] ++ [(.advance,true)]
private def refinement : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) refinementScript
  let q ← mSample 1 (m := 3) (by decide) (startPlant 2) refinementScript
  let sp ← lastState p
  let sq ← lastState q
  fields [
    ("equal",FindingValue.encode [pairs101 == model101,pairs213 == model213,pairs214 == model214]),
    ("crashPaired",FindingValue.encode [crashPairs (radix 1 1) model101,crashPairs (radix 2 3) model213,
      crashPairs (radix 2 4) model214]),
    ("word",FindingValue.encode (obs p)), ("modularWord",FindingValue.encode (obs q)),
    ("wordProjectionEqual",FindingValue.encode (projectKey (m := 3) (by decide) sp == modelKey sq.1 sq.2))]

private def credit (emission : Bool) {h : Nat} (edge : Plant h × Event × Plant h) : Bool :=
  let (s,event,t) := edge
  (List.range (cap h)).all fun g =>
    let c := fun (u : Plant h) => bit (decide (u.1.status g = .fresh)) + bit (emission && u.2 g)
    decide (bit (replyAt g (if emission then .emitted else .first) event) + c t ≤ c s)

private def retainScript : Script := normals [.begin 1,.advance,.cancel 1,.emit 1,.emit 1,.advance,.emit 1]
private def once : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) retainScript
  let q ← mSample 1 (m := 3) (by decide) (startPlant 2) retainScript
  let t ← lastState p
  let retained ← atState p 1
  let retry ← pSample 1 (startPlant 2) (normals [.begin 1,.emit 1,.begin 1,.emit 1])
  fields [("word",FindingValue.encode (obs p)),("modularWord",FindingValue.encode (obs q)),("emissions",FindingValue.encode (t.1.emissions 1)),
    ("retainedPermit",FindingValue.encode (retained.2 1)),("retry",FindingValue.encode (obs retry)),
    ("atMostOneFirst",FindingValue.encode (graph10.2.all (credit false) && graph21.2.all (credit false))),
    ("atMostOneEmit",FindingValue.encode (graph10.2.all (credit true) && graph21.2.all (credit true)))]

private def freshScript : Script := normals [.cancel 0,.begin 0]
private def freshCancel : Option FindingValue := do
  let p ← pSample 0 (startPlant 1) freshScript
  let t ← lastState p
  fields [("word",FindingValue.encode (obs p)),("status",FindingValue.encode (statusName (t.1.status 0))),
    ("permit",FindingValue.encode (t.2 0)),("emissions",FindingValue.encode (t.1.emissions 0))]

private def cancelScript : Script := normals [.cancel 1,.advance] ++ [(.begin 1,true)] ++ normals [.begin 1,.advance]
private def cancelPersists : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) cancelScript
  let before ← atState p 2
  let t ← lastState p
  fields [("word",FindingValue.encode (obs p)),("statuses",FindingValue.encode (p.map fun row => statusName (row.2.1.status 1))),
    ("liveAtRetry",FindingValue.encode (decide (Live 2 before.1.epoch 1))),
    ("evicted",FindingValue.encode (decide (plantTruth t (1,.evictedUnknown)))),("emissions",FindingValue.encode (t.1.emissions 1))]

private def lateScript : Script := normals [.begin 0,.begin 1,.cancel 1,.emit 1,.emit 1]
private def plantSlots {h : Nat} (s : Plant h) (count : Nat) :=
  (List.range count).map fun g => statusName (s.1.status g)
private def plantPermits {h : Nat} (s : Plant h) (count : Nat) := (List.range count).map s.2
private def plantEmissions {h : Nat} (s : Plant h) (count : Nat) := (List.range count).map s.1.emissions

private def lateCancel : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) lateScript
  let before ← atState p 1
  let after ← atState p 2
  let t ← lastState p
  let cancel ← pSample 1 (startPlant 2) (normals [.cancel 1])
  let ct ← lastState cancel
  fields [("word",FindingValue.encode (obs p)),("beforePermits",FindingValue.encode (plantPermits before 2)),
    ("afterPermits",FindingValue.encode (plantPermits after 2)),("beforeStatuses",FindingValue.encode (plantSlots before 2)),
    ("afterStatuses",FindingValue.encode (plantSlots after 2)),("emissions",FindingValue.encode (plantEmissions t 2)),
    ("freshReply",FindingValue.encode (obs cancel)),("freshStatus",FindingValue.encode (statusName (ct.1.status 1))),
    ("freshPermit",FindingValue.encode (ct.2 1))]

private def evictScript : Script := normals [.begin 0,.advance,.emit 0,.probe 0,.advance]
private def evict : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) evictScript
  let before ← atState p 1
  let emitted ← atState p 2
  let probed ← atState p 3
  let t ← lastState p
  let future := plantGraph 1 before
  fields [("word",FindingValue.encode (obs p)),("ghostPermit",FindingValue.encode (before.2 0)),
    ("staleUnchanged",FindingValue.encode (plantKey before == plantKey emitted && plantKey emitted == plantKey probed)),
    ("tooOldPermitted",FindingValue.encode (permitted 1 t (.emit 0))),
    ("reusedResidue",FindingValue.encode ((project 3 (by decide) t).1.1.val == 0)),
    ("permanentlyEvicted",FindingValue.encode (future.1.all fun s => decide (plantTruth s (0,.evictedUnknown)))),
    ("noLaterEmission",FindingValue.encode (future.1.all fun s => s.1.emissions 0 == before.1.emissions 0))]

private def crashScript : Script := [(.begin 0,false),(.emit 0,true),(.emit 0,false)]
private def priorCrashScript : Script := normals [.begin 0,.emit 0,.begin 1] ++ [(.probe 1,true)]
private def crashCase : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) crashScript
  let q ← mSample 1 (m := 3) (by decide) (startPlant 2) crashScript
  let t ← lastState p
  let u ← lastState q
  let prior ← pSample 1 (startPlant 2) priorCrashScript
  let before ← atState prior 2
  let after ← lastState prior
  fields [("word",FindingValue.encode (obs p)),("modularWord",FindingValue.encode (obs q)),("epoch",FindingValue.encode t.1.epoch),
    ("status",FindingValue.encode (statusName (t.1.status 0))),("emissions",FindingValue.encode (t.1.emissions 0)),
    ("projectedEndpoint",FindingValue.encode (projectKey (m := 3) (by decide) t == modelKey u.1 u.2)),
    ("priorWord",FindingValue.encode (obs prior)),("beforePermits",FindingValue.encode (plantPermits before 2)),
    ("afterPermits",FindingValue.encode (plantPermits after 2)),("retainedCounts",FindingValue.encode (plantEmissions after 2)),
    ("durableUnchanged",FindingValue.encode (before.1.epoch == after.1.epoch &&
      plantSlots before 5 == plantSlots after 5 && plantEmissions before 5 == plantEmissions after 5))]

private def wrapScript : Script := normals [.advance,.begin 2,.emit 0]
private def wrap : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) wrapScript
  let good ← mSample 1 (m := 3) (by decide) (startPlant 2) wrapScript
  let bad ← mSample 1 (m := 2) (by decide) (startPlant 2) wrapScript
  let pp ← atState p 1
  let gp ← atState good 1
  let bp ← atState bad 1
  let t ← lastState p
  let gt ← lastState good
  let bt ← lastState bad
  fields [("plantWord",FindingValue.encode (obs p)),("goodWord",FindingValue.encode (obs good)),("badWord",FindingValue.encode (obs bad)),
    ("plantEmissions",FindingValue.encode (t.1.emissions 0)),("staleAdmitted",FindingValue.encode (permitted 1 pp (.emit 0))),
    ("live",FindingValue.encode (decide (Live 2 pp.1.epoch 0))),
    ("encodedEqual",FindingValue.encode [decide (encode 3 (by decide) (.emit 0) = encode 3 (by decide) (.emit 2)),
      decide (encode 2 (by decide) (.emit 0) = encode 2 (by decide) (.emit 2))]),
    ("prefixProjectionEqual",FindingValue.encode [projectKey (m := 3) (by decide) pp == modelKey gp.1 gp.2,
      projectKey (m := 2) (by decide) pp == modelKey bp.1 bp.2]),
    ("newestPermits",FindingValue.encode [gp.2.2 0,gt.2.2 0,bp.2.2 0,bt.2.2 0]),
    ("envelopeMatches",FindingValue.encode [pairs213 == model213,pairs212 == model212])]

private def aliasPrefix : Script := normals [.advance,.advance]
private def aliasCase : Option FindingValue := do
  let p ← pSample 1 (startPlant 2) aliasPrefix
  let t ← lastState p
  let a ← mSample 1 (m := 3) (by decide) (startPlant 2) (aliasPrefix ++ normals [.probe 0]) true
  let b ← mSample 1 (m := 3) (by decide) (startPlant 2) (aliasPrefix ++ normals [.probe 3]) true
  let ac ← mSample 1 (m := 3) (by decide) (startPlant 2) (aliasPrefix ++ [(.probe 0,true)]) true
  let cut ← atState a 1
  let c ← lastState a
  let u ← lastState b
  fields [("epoch",FindingValue.encode t.1.epoch),("logicalPermission",FindingValue.encode [permitted 1 t (.probe 0),permitted 1 t (.probe 3)]),
    ("encodedEqual",FindingValue.encode (decide (encode 3 (by decide) (.probe 0) = encode 3 (by decide) (.probe 3)))),
    ("aliasedWord",FindingValue.encode (obs a)),("liveWord",FindingValue.encode (obs b)),("aliasedCrashWord",FindingValue.encode (obs ac)),
    ("projectionEqual",FindingValue.encode (projectKey (m := 3) (by decide) t == modelKey cut.1 cut.2 &&
      modelKey c.1 c.2 == modelKey u.1 u.2))]

private def unPostScript := normals [.begin 0,.advance,.emit 0]
private def unfencedPost : Option FindingValue := do
  let p ← sample uRows uStart unPostScript
  let before ← atState p 1
  let t ← lastState p
  let fenced ← pSample 1 (startPlant 2) unPostScript
  fields [("word",FindingValue.encode (obs p)),("fencedWord",FindingValue.encode (obs fenced)),
    ("evicted",FindingValue.encode (!decide (Live 1 before.epoch 0))),
    ("carriedPermit",FindingValue.encode before.permit),("attributed",FindingValue.encode t.attributed)]

private def unDupScript := normals [.begin 0,.emit 0,.advance,.begin 0,.emit 0]
private def unfencedDuplicate : Option FindingValue := do
  let p ← sample uRows uStart unDupScript
  let spent ← atState p 1
  let advanced ← atState p 2
  let renewed ← atState p 3
  let t ← lastState p
  fields [("word",FindingValue.encode (obs p)),("firstAttribution",FindingValue.encode spent.attributed),
    ("permits",FindingValue.encode [spent.permit,advanced.permit,renewed.permit,t.permit]),("attributed",FindingValue.encode t.attributed)]

private def publicScript (crash : Bool) : Script := [(.begin 0,crash),(.advance,false),(.probe 0,false)]
private def publicReply : Option Reply → Option Reply
  | some .first => none
  | r => r
private def publicTarget : List (Option Reply) := [none,some .advanced,some (.probeStatus none)]

private def publicCase : Option FindingValue := do
  let normal ← pSample 1 (startPlant 2) (publicScript false)
  let crashed ← pSample 1 (startPlant 2) (publicScript true)
  let n ← lastState normal
  let c ← lastState crashed
  let choices := (List.replicate 3 [false,true]).foldr
    (fun bits tails => bits.flatMap fun bit => tails.map (bit :: ·)) [[]]
  let compatible := choices.filterMap fun bits => do
    let path ← pSample 1 (startPlant 2) (List.zip [.begin 0,.advance,.probe 0] bits)
    if path.map (publicReply ∘ Prod.fst) = publicTarget then lastState path else none
  fields [("raw",FindingValue.encode [obs normal,obs crashed]),
    ("public",FindingValue.encode ([normal,crashed].map fun p => p.map (replyName ∘ publicReply ∘ Prod.fst))),
    ("historical",FindingValue.encode [statusName (n.1.status 0),statusName (c.1.status 0)]),
    ("projectionEqual",FindingValue.encode (projectKey (m := 3) (by decide) n == projectKey (m := 3) (by decide) c)),
    ("compatibleCount",FindingValue.encode compatible.length),
    ("definiteProcessed",FindingValue.encode (compatible.all fun s => decide (plantTruth s (0,.processed)))),
    ("definiteUnprocessed",FindingValue.encode (compatible.all fun s => decide (plantTruth s (0,.unprocessed)))),
    ("evictedUnknown",FindingValue.encode (compatible.all fun s => decide (plantTruth s (0,.evictedUnknown))))]

private def traceEnd {S : Type} (start : S) : Trace S → S
  | [] => start
  | (_,t) :: rest => traceEnd t rest

private def wordOf {S : Type} (script : Script) (trace : Trace S) : Word :=
  (script.zip trace).map fun ((a,_),(o,_)) => (a,o)

private theorem plantSample_run {h d : Nat} {s : Plant h} {script : Script} {trace : Trace (Plant h)}
    (ok : pSample d s script = some trace) :
    Run (plantSource h d) s (wordOf script trace) (traceEnd s trace) := by
  induction script generalizing s trace with
  | nil =>
    have eq : ([] : Trace (Plant h)) = trace := Option.some.inj ok
    subst trace
    exact .here
  | cons head rest ih =>
    obtain ⟨a,crash⟩ := head
    cases picked : (plantRows d s a).find? (fun row => row.1.isNone == crash) with
    | none => simp [pSample,sample,picked] at ok
    | some row =>
      obtain ⟨o,t⟩ := row
      cases tail : pSample d t rest with
      | none =>
        have empty : sample (plantRows d) t rest = none := tail
        simp [pSample,sample,picked,empty] at ok
      | some traceTail =>
        have eq : (o,t) :: traceTail = trace := by
          simpa [pSample,sample,picked,show sample (plantRows d) t rest = some traceTail from tail] using ok
        subst trace
        obtain ⟨permitted,edge⟩ := plantRows_sound (List.mem_of_find?_eq_some picked)
        exact .next permitted edge (ih tail)

private def namedTrace {h : Nat} (d : Nat) (s : Plant h) (script : Script)
    (ok : (pSample d s script).isSome) := (pSample d s script).get ok

private theorem namedRun {h d : Nat} {s : Plant h} {script : Script} (ok : (pSample d s script).isSome) :
    Run (plantSource h d) s (wordOf script (namedTrace d s script ok))
      (traceEnd s (namedTrace d s script ok)) :=
  plantSample_run (Option.some_get ok).symm

private def retainTrace := namedTrace 1 (startPlant 2) retainScript (by rfl)
private def retainCut := traceEnd (startPlant 2) retainTrace
private theorem retainCut_checked :
    let word := [(.begin 1, some .first),(.advance,some .advanced),(.cancel 1,some .tooLate),
      (.emit 1,some .emitted),(.emit 1,some .noPermit),(.advance,some .advanced),(.emit 1,some .stale)]
    Run (plantSource 2 1) (startPlant 2) word retainCut ∧
    Run (modularSource 2 1 3) (project 3 (by decide) (startPlant 2))
      (word.map fun (a,o) => (encode 3 (by decide) a,o)) (project 3 (by decide) retainCut) ∧
    retainCut.1.emissions 1 = 1 ∧
    word.countP (replyAt 1 .first) ≤ 1 ∧ word.countP (replyAt 1 .emitted) ≤ 1 := by
  have run : Run (plantSource 2 1) (startPlant 2) (wordOf retainScript retainTrace) retainCut := namedRun (by rfl)
  exact ⟨run,project_run (by decide) (by decide) (by decide) run ⟨Nat.le_refl _,fun _ _ => ⟨rfl,rfl⟩⟩,
    rfl,observable_at_most_once run 1⟩

private def evictedTrace := namedTrace 1 (startPlant 2) (normals [.begin 0,.advance]) (by rfl)
private def evictedCut := traceEnd (startPlant 2) evictedTrace
private theorem evictedCut_checked :
    Run (plantSource 2 1) (startPlant 2) [(.begin 0,some .first),(.advance,some .advanced)] evictedCut ∧
    evictedCut.2 0 = true ∧ plantTruth evictedCut (0,.evictedUnknown) ∧
    plantStep 2 1 evictedCut (.emit 0) = some (.stale,evictedCut) ∧
    plantStep 2 1 evictedCut (.probe 0) = some (.probeStatus none,evictedCut) ∧
    ∀ {t ws}, Run (plantSource 2 1) evictedCut ws t →
      plantTruth t (0,.evictedUnknown) ∧ ws.countP (replyAt 0 .emitted) = 0 := by
  have gone : 0 + 2 < evictedCut.1.epoch := by decide
  exact ⟨namedRun (script := normals [.begin 0,.advance]) (by rfl),rfl,gone,rfl,rfl,
    fun run => ⟨evicted_permanent run gone,evicted_no_later_emission run gone⟩⟩

private def crashBefore := traceEnd (startPlant 2)
  (namedTrace 1 (startPlant 2) (normals [.begin 0,.emit 0,.begin 1]) (by rfl))
private def crashAfter := traceEnd crashBefore (namedTrace 1 crashBefore [(.probe 1,true)] (by rfl))
private theorem crashCut_checked :
    Run (plantSource 2 1) (startPlant 2) [(.begin 0,some .first),(.emit 0,some .emitted),(.begin 1,some .first)] crashBefore ∧
    (plantSource 2 1).permitted crashBefore (.probe 1) ∧
    crashAfter.1 = crashBefore.1 ∧ crashAfter.2 = (fun _ => false) ∧
    crashAfter.1.emissions 0 = 1 ∧
    (none,project 3 (by decide) crashAfter) ∈
      (table 2 1 3).toEnumeration.successors (project 3 (by decide) crashBefore) (.probe 1) := by
  have step : (plantSource 2 1).step crashBefore (.probe 1) none crashAfter := rfl
  have reset := (modular_crash_resets (D := 1) (project 3 (by decide) crashBefore)
    (project 3 (by decide) crashAfter) (.probe 1)).mpr rfl
  exact ⟨namedRun (script := normals [.begin 0,.emit 0,.begin 1]) (by rfl),rfl,
    (crash_preserves_durable step).1,(crash_preserves_durable step).2.1,
    rfl,((modular_corresponds 2 1 3).1.1 _ _ _ _).mpr reset⟩

private def capScript := normals [.advance,.advance,.advance]
private def atCapCut := traceEnd (startPlant 2) (namedTrace 1 (startPlant 2) capScript (by rfl))
private theorem advance_beyond_cap_checked :
    Run (plantSource 2 1) (startPlant 2) [(.advance,some .advanced),(.advance,some .advanced),(.advance,some .advanced)] atCapCut ∧
    atCapCut.1.epoch = 5 ∧ (plantSource 2 1).permitted atCapCut .advance ∧
    (modularSource 2 1 3).permitted (project 3 (by decide) atCapCut) .advance :=
  ⟨namedRun (script := capScript) (by rfl),rfl,rfl,rfl⟩

private def publicProcessed := traceEnd (startPlant 2)
  (namedTrace 1 (startPlant 2) (publicScript false) (by rfl))
private def publicFresh := traceEnd (startPlant 2)
  (namedTrace 1 (startPlant 2) (publicScript true) (by rfl))
private theorem publicCut_checked :
    Run (plantSource 2 1) (startPlant 2) [(.begin 0,some .first),(.advance,some .advanced),(.probe 0,some (.probeStatus none))] publicProcessed ∧
    Run (plantSource 2 1) (startPlant 2) [(.begin 0,none),(.advance,some .advanced),(.probe 0,some (.probeStatus none))] publicFresh ∧
    project 3 (by decide) publicProcessed = project 3 (by decide) publicFresh ∧
    plantTruth publicProcessed (0,.processed) ∧ plantTruth publicFresh (0,.unprocessed) :=
  ⟨namedRun (script := publicScript false) (by rfl),namedRun (script := publicScript true) (by rfl),
    eviction_public_evidence.2.2.1,
    eviction_public_evidence.2.2.2.1,eviction_public_evidence.2.2.2.2.1⟩

def cases : List (String × FindingValue) := [
  ("m6-live-and-offer",liveOffer),
  ("m6-paired-refinement",refinement.getD .null),
  ("m6-once-and-retained-permit",once.getD .null),
  ("m6-fresh-cancel",freshCancel.getD .null),
  ("m6-cancel-persists",cancelPersists.getD .null),
  ("m6-late-cancel",lateCancel.getD .null),
  ("m6-eviction-no-emit",evict.getD .null),
  ("m6-crash-clears-volatile",crashCase.getD .null),
  ("m6-stale-wrap-threshold",wrap.getD .null),
  ("m6-unpromised-alias",aliasCase.getD .null),
  ("m6-unfenced-post-eviction",unfencedPost.getD .null),
  ("m6-unfenced-duplicate",unfencedDuplicate.getD .null),
  ("m6-evicted-public-belief",publicCase.getD .null)]

end Core3FindingM6
