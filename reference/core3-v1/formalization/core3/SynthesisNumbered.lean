import Synthesis
import OracleTransport

namespace SourceOracle.Synthesis
open Core3 (Moore)

variable {S A O : Type*} [DecidableEq S]

structure Numbered (S A O : Type*) (k : Nat) where
  ctl : Moore A O (Fin k)
  cert : List (S × Fin k)
  m0 : Fin k

private def index (R : List (List S)) (b0 : List S) (live : b0 ∈ R) (B : List S) : Fin R.length :=
  if h : R.idxOf B < R.length then ⟨R.idxOf B, h⟩
  else ⟨R.idxOf b0, List.idxOf_lt_length_of_mem live⟩

private theorem get_index {R : List (List S)} {b0 : List S} (live : b0 ∈ R) {B : List S}
    (h : B ∈ R) : R[index R b0 live B] = B := by
  simp only [index, dite_eq_left (List.idxOf_lt_length_of_mem h), Fin.getElem_fin]
  exact List.getElem_idxOf _

/-- Direct indexing into a carrier large enough for the reachable beliefs.
Unused slots decode to the initial belief; an unproducible reply can reset to
its index. All certified edges use the actual posterior. -/
def Result.numberInto (r : Result S A O) (live : r.b0 ∈ r.reachable)
    {k : Nat} (bound : r.reachable.length ≤ k) : Numbered S A O k :=
  let code := fun B => (index r.reachable r.b0 live B).castLE bound
  let decode := fun (i : Fin k) => (r.reachable[i.val]?).getD r.b0
  ⟨⟨fun i => r.ctl.move (decode i), fun i o => code (r.ctl.update (decode i) o)⟩,
    r.cert.map (fun (s,B) => (s,code B)), code r.b0⟩

def Result.number (r : Result S A O) (live : r.b0 ∈ r.reachable) : Numbered S A O r.reachable.length :=
  r.numberInto live (Nat.le_refl _)

theorem Result.numberInto_of_invariant [DecidableEq O] {e : Enumeration S A O} {initial : List S}
    {r : Result S A O} (inv : CertificateInvariant e r.ctl r.cert)
    (start : ∀ s ∈ initial, (s,r.b0) ∈ r.cert)
    (slots : ∀ s B, (s,B) ∈ r.cert → B ∈ r.reachable)
    (live : r.b0 ∈ r.reachable) {k : Nat} (bound : r.reachable.length ≤ k) :
    let q := r.numberInto live bound
    certifyInitial e q.ctl q.cert initial q.m0 = true := by
  let code := fun B => (index r.reachable r.b0 live B).castLE bound
  let q := r.numberInto live bound
  have lift {s B} (h : (s,B) ∈ r.cert) : (s,code B) ∈ q.cert :=
    List.mem_map.mpr ⟨(s,B),h,rfl⟩
  apply certifyInitial_of_invariant
  · intro s i hi
    obtain ⟨⟨t,B⟩, ht, eq⟩ := List.mem_map.mp hi
    have eq' : (t,code B) = (s,i) := eq
    cases eq'
    have hb := slots _ B ht
    have dec : (r.reachable[(code B).val]?).getD r.b0 = B := by
      change (r.reachable[(index r.reachable r.b0 live B).val]?).getD r.b0 = B
      rw [List.getElem?_eq_getElem (index r.reachable r.b0 live B).isLt]
      exact get_index live hb
    have hm : q.ctl.move (code B) = r.ctl.move B := congrArg r.ctl.move dec
    have hu (o : O) : q.ctl.update (code B) o = code (r.ctl.update B o) :=
      congrArg (fun D => code (r.ctl.update D o)) dec
    obtain ⟨ready, post⟩ := inv s B ht
    refine ⟨by rw [hm]; exact ready, ?_⟩
    intro o t' he
    rw [hm] at he
    rw [hu]
    exact lift (post o t' he)
  · exact fun s hs => lift (start s hs)

variable {e : Enumeration S A O} {states initial : List S} {cmds : List A}
    [DecidableEq O] {r : Result S A O}

theorem Result.numberInto_certifies (closed : ClosedStates e states cmds) (covers : initial ⊆ states)
    (found : synthesize e states cmds initial = some r) (live : r.b0 ∈ r.reachable)
    {k : Nat} (bound : r.reachable.length ≤ k) :
    let q := r.numberInto live bound
    certifyInitial e q.ctl q.cert initial q.m0 = true := by
  obtain ⟨inv, start, _, pair, _, _⟩ := synthesize_invariant closed covers found
  exact Result.numberInto_of_invariant inv start (fun s B h => ((pair s B).mp h).1) live bound

theorem Result.number_certifies (closed : ClosedStates e states cmds) (covers : initial ⊆ states)
    (found : synthesize e states cmds initial = some r) (live : r.b0 ∈ r.reachable) :
    certifyInitial e (r.number live).ctl (r.number live).cert initial (r.number live).m0 = true :=
  Result.numberInto_certifies closed covers found live (Nat.le_refl _)

theorem number_win_certifies (closed : ClosedStates e states cmds) (covers : initial ⊆ states)
    (found : synthesize e states cmds initial = some r) :
    ∃ q : Numbered S A O (win e states cmds).length,
      certifyInitial e q.ctl q.cert initial q.m0 = true := by
  obtain ⟨_, _, live, _, _, sub⟩ := synthesize_invariant closed covers found
  exact ⟨r.numberInto live sub.length_le,
    Result.numberInto_certifies closed covers found live sub.length_le⟩

/-- The returned controller has explicitly numbered memory and the same all-depth
source guarantee. The upper bound is on the carrier, not just visited slots. -/
theorem finite_memory_sufficient {src : Source S A O} (exactRows : Corresponds src e)
    (closed : ClosedStates e states cmds) (covers : initial ⊆ states)
    (found : synthesize e states cmds initial = some r) :
    r.reachable.length ≤ (win e states cmds).length ∧
      (win e states cmds).length ≤ 2 ^ states.length ∧
      ∃ q : Numbered S A O r.reachable.length,
        (certifyInitial e q.ctl q.cert initial q.m0 = true) ∧
        ∀ s ∈ initial, ∀ n, Safe src q.ctl n s q.m0 := by
  obtain ⟨_, _, live, _, _, sub⟩ := synthesize_invariant closed covers found
  have pass := Result.number_certifies closed covers found live
  exact ⟨sub.length_le, win_length_le .., r.number live, pass,
    certifyInitial_sound exactRows _ _ pass⟩

/-- Numbered synthesis feeds the GameMap certificate verifier directly, with
the original initial index and exactly the original reachable-memory type. -/
theorem synthesize_transport {H : Core3.Arena} (f : Core3.GameMap e.arena H)
    [∀ s t, Decidable ((s,t) ∈ f.R)] [DecidableEq H.State]
    {eh : Enumeration H.State H.Cmd H.Obs} (hh : Corresponds H.asSource eh)
    (closed : ClosedStates e states cmds) (covers : initial ⊆ states) (nonempty : initial ≠ [])
    (found : synthesize e states cmds initial = some r) (live : r.b0 ∈ r.reachable)
    (targets : List H.State) (targetCover : ∀ t, H.valid t → t ∈ targets)
    (targetInitial : List H.State)
    (related : ∀ t ∈ targetInitial, ∃ s ∈ initial, (s,t) ∈ f.R) :
    let q := r.number live
    let ctl : Moore H.Cmd H.Obs (Fin r.reachable.length) := q.ctl.mapGame f
    let cert := transportCert f targets q.cert
    certifyInitial eh ctl cert targetInitial q.m0 = true ∧
      ∀ t ∈ targetInitial, ∀ n, Safe H.asSource ctl n t q.m0 := by
  let q := r.number live
  have pass := transport_certify f (Enumeration.arena_corresponds e) hh q.ctl q.cert nonempty
    (Result.number_certifies closed covers found live) targets targetCover targetInitial related
  exact ⟨pass, certifyInitial_sound hh _ _ pass⟩

end SourceOracle.Synthesis
