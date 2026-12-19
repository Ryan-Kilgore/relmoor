namespace AgentTurn

inductive Phase where
  | ready | inferring | waiting | doing | canceling | completed | failed | canceled
  deriving DecidableEq, Repr

inductive Command where
  | infer | recover | tools | tool | settle_one | next | resume | cancel_tool | complete | fail | cancel
  deriving DecidableEq, Repr

inductive Kind where
  | move | effect | finish
  deriving DecidableEq, Repr

inductive Source where
  | worker | provider | runner | operator
  deriving DecidableEq, Repr

inductive Disposition where
  | committed | absent
  deriving DecidableEq, Repr

structure Join where
  addressed : Bool
  fenced : Bool
  drained : Bool
  completeObservation : Bool
  disposition : Option Disposition
  deriving Repr

structure Facts where
  source : Source
  epoch : Nat
  ordinal : Nat
  evidence : Join
  deriving Repr

structure Turn where
  phase : Phase
  revision : Nat
  epoch : Nat
  openCalls : List Nat
  deriving Repr

structure Edge where
  kind : Kind
  to : Phase
  deriving DecidableEq, Repr

-- M4.1 multi-obligation kernel: .doing permits dispatching additional
-- non-conflicting tool calls (.tool) and settling individual calls
-- (.settle_one) while other calls in the same epoch remain open.
def edge : Phase → Command → Option Edge
  | .ready, .infer => some ⟨.move, .inferring⟩
  | .inferring, .recover => some ⟨.move, .ready⟩
  | .inferring, .tools => some ⟨.move, .waiting⟩
  | .waiting, .tool => some ⟨.effect, .doing⟩
  | .doing, .tool => some ⟨.effect, .doing⟩
  | .doing, .settle_one => some ⟨.move, .doing⟩
  | .canceling, .settle_one => some ⟨.move, .canceling⟩
  | .doing, .next => some ⟨.move, .waiting⟩
  | .doing, .resume => some ⟨.move, .ready⟩
  | .doing, .cancel_tool => some ⟨.move, .canceling⟩
  | .inferring, .complete => some ⟨.finish, .completed⟩
  | .inferring, .fail | .doing, .fail | .ready, .fail => some ⟨.finish, .failed⟩
  | .ready, .cancel | .inferring, .cancel | .waiting, .cancel | .canceling, .cancel =>
    some ⟨.finish, .canceled⟩
  | _, _ => none

def joined (j : Join) : Bool :=
  j.addressed && j.fenced && j.drained && j.completeObservation && j.disposition.isSome

-- Epoch equality for completion is distinct from the addressed evidence premise.
def providerResult (s : Turn) (f : Facts) : Bool :=
  f.source == .provider && f.epoch == s.epoch

def closedOne (s : Turn) (f : Facts) : Bool :=
  f.source == .runner && f.epoch == s.epoch && (s.openCalls.contains f.ordinal) && joined f.evidence

def closedAll (s : Turn) (f : Facts) : Bool :=
  closedOne s f && (s.openCalls.erase f.ordinal).isEmpty

def closedPartial (s : Turn) (f : Facts) : Bool :=
  closedOne s f && !(s.openCalls.erase f.ordinal).isEmpty

def authorized (s : Turn) (c : Command) (f : Facts) : Bool :=
  match s.phase, c with
  | .inferring, .complete | .inferring, .tools => providerResult s f
  | .inferring, .fail => f.source == .worker || providerResult s f
  | .waiting, .tool | .doing, .tool => f.source == .worker && !(s.openCalls.contains f.ordinal)
  | .doing, .settle_one | .canceling, .settle_one => closedPartial s f
  | .doing, .next | .doing, .resume | .doing, .fail | .canceling, .cancel => closedAll s f
  | .doing, .cancel_tool | _, .cancel => f.source == .operator
  | _, _ => f.source == .worker

def terminal : Phase → Bool
  | .completed | .failed | .canceled => true
  | _ => false

def step (s : Turn) (c : Command) (f : Facts) : Option Turn :=
  if authorized s c f then
    (edge s.phase c).map fun e =>
      { s with
        phase := e.to
        epoch := if c == .infer then s.epoch + 1 else s.epoch
        openCalls :=
          if c == .tool then f.ordinal :: s.openCalls
          else if closedOne s f then s.openCalls.erase f.ordinal
          else s.openCalls }
  else none

theorem enabled_unique (p : Phase) (c : Command) {a b : Edge}
    (ha : edge p c = some a) (hb : edge p c = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

theorem pinned_revision (s t : Turn) (c : Command) (f : Facts)
    (h : step s c f = some t) : t.revision = s.revision := by
  unfold step at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · contradiction

theorem terminal_has_no_step (s : Turn) (c : Command) (f : Facts)
    (h : terminal s.phase = true) : step s c f = none := by
  cases s with
  | mk phase revision epoch openCalls =>
    cases phase <;> cases c <;> simp [terminal, step, edge] at h ⊢

theorem accepted_authorized (s t : Turn) (c : Command) (f : Facts)
    (h : step s c f = some t) : authorized s c f = true := by
  cases ha : authorized s c f with
  | false => simp [step, ha] at h
  | true => rfl

theorem provider_completions_require_match (s t : Turn) (c : Command) (f : Facts)
    (hp : s.phase = .inferring) (hc : c = .complete ∨ c = .tools ∨ (c = .fail ∧ f.source = .provider))
    (h : step s c f = some t) : providerResult s f = true := by
  have ok := accepted_authorized s t c f h
  rcases hc with rfl | rfl | ⟨rfl, hf⟩
  · simpa [authorized, hp] using ok
  · simpa [authorized, hp] using ok
  · simpa [authorized, hp, hf] using ok

private theorem erase_nonempty_of_other {l : List Nat} {a b : Nat}
    (hne : a ≠ b) (ha : a ∈ l) : (l.erase b).isEmpty = false := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.erase_cons]
    split
    · rename_i hxb
      have hxb' : x = b := beq_iff_eq.mp hxb
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd hxb' hne
      · cases xs with
        | nil => cases ha'
        | cons y ys => rfl
    · rfl

-- Core M4.1 safety theorem: settling tool b while another tool a remains open
-- cannot authorize resume, next, fail, or terminal cancel.
theorem partial_settle_cannot_resume (s : Turn) (c : Command) (f : Facts) {a : Nat}
    (hp : (s.phase = .doing ∧ (c = .next ∨ c = .resume ∨ c = .fail)) ∨
          (s.phase = .canceling ∧ c = .cancel))
    (hne : a ≠ f.ordinal) (ha : a ∈ s.openCalls) :
    step s c f = none := by
  have hneEmpty : (s.openCalls.erase f.ordinal).isEmpty = false :=
    erase_nonempty_of_other hne ha
  have hclosedAll : closedAll s f = false := by
    simp [closedAll, hneEmpty]
  have hauth : authorized s c f = false := by
    rcases hp with ⟨hp, rfl | rfl | rfl⟩ | ⟨hp, rfl⟩ <;> simp [authorized, hp, hclosedAll]
  simp [step, hauth]

private theorem eq_nil_of_isEmpty {l : List Nat} (h : l.isEmpty = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

theorem dispatched_exit_requires_all_joined (s t : Turn) (c : Command) (f : Facts)
    (hp : (s.phase = .doing ∧ (c = .next ∨ c = .resume ∨ c = .fail)) ∨
          (s.phase = .canceling ∧ c = .cancel))
    (h : step s c f = some t) : closedAll s f = true ∧ t.openCalls = [] := by
  have ok : authorized s c f = closedAll s f := by
    rcases hp with ⟨hp, rfl | rfl | rfl⟩ | ⟨hp, rfl⟩ <;> simp [authorized, hp]
  have j : closedAll s f = true := ok.symm.trans (accepted_authorized s t c f h)
  have hco : closedOne s f = true := (Bool.and_eq_true _ _ |>.mp j).1
  have hemp : (s.openCalls.erase f.ordinal).isEmpty = true := (Bool.and_eq_true _ _ |>.mp j).2
  refine ⟨j, ?_⟩
  rcases hp with ⟨hp, rfl | rfl | rfl⟩ | ⟨hp, rfl⟩ <;>
    simp [step, ok, j, hco, edge, hp] at h <;> cases h <;>
    exact eq_nil_of_isEmpty hemp

theorem dispatched_cancel_retains_all_obligations (s t : Turn) (f : Facts)
    (hp : s.phase = .doing) (h : step s .cancel_tool f = some t) :
    t.phase = .canceling ∧ t.openCalls = s.openCalls := by
  by_cases hs : f.source = .operator
  · simp [step, authorized, hp, hs, edge, closedOne] at h
    cases h
    exact ⟨rfl, rfl⟩
  · simp [step, authorized, hp, hs] at h

-- Connecting the phase guards to openCalls non-emptiness is a reachable-state invariant.
def phaseHasObligation : Phase → Bool
  | .doing | .canceling => true
  | _ => false

def obligationShape (s : Turn) : Prop :=
  (!s.openCalls.isEmpty) = phaseHasObligation s.phase

theorem initially_no_obligation (revision : Nat) :
    obligationShape ⟨.ready, revision, 0, []⟩ := rfl

private theorem no_close_when_empty (s : Turn) (f : Facts)
    (he : s.openCalls = []) : closedOne s f = false := by
  simp [closedOne, he]

private theorem operator_cannot_join (s : Turn) (f : Facts)
    (hs : f.source = .operator) : closedOne s f = false := by
  simp [closedOne, hs]

theorem obligation_shape_preserved (s t : Turn) (c : Command) (f : Facts)
    (hw : obligationShape s) (h : step s c f = some t) : obligationShape t := by
  unfold step at h
  split at h
  · rename_i ha
    obtain ⟨edgeSpec, he, rfl⟩ := Option.map_eq_some_iff.mp h
    cases s with
    | mk p r epoch openCalls =>
      unfold obligationShape at hw ⊢
      cases p <;> cases c <;> simp [edge] at he <;> subst edgeSpec <;>
        simp only [phaseHasObligation, authorized] at hw ha ⊢
      all_goals first
      | (simp; done)
      | (have hempty : openCalls = [] := eq_nil_of_isEmpty (by simpa using hw);
         simp [hempty, closedOne]; done)
      | (have hco : closedOne ⟨_, r, epoch, openCalls⟩ f = true := (Bool.and_eq_true _ _ |>.mp ha).1;
         have hrem := (Bool.and_eq_true _ _ |>.mp ha).2;
         simp [hco, hrem]; done)
      | (have hco : closedOne ⟨_, r, epoch, openCalls⟩ f = true := (Bool.and_eq_true _ _ |>.mp ha).1;
         have hrem := (Bool.and_eq_true _ _ |>.mp ha).2;
         have hnil : openCalls.erase f.ordinal = [] := eq_nil_of_isEmpty hrem;
         simp [hco, hnil]; done)
      | (have hop : f.source = .operator := beq_iff_eq.mp ha;
         simp [operator_cannot_join _ f hop, hw]; done)
  · contradiction

def phases : List Phase :=
  [.ready, .inferring, .waiting, .doing, .canceling, .completed, .failed, .canceled]

def commands : List Command :=
  [.infer, .recover, .tools, .tool, .settle_one, .next, .resume, .cancel_tool, .complete, .fail, .cancel]

theorem phases_complete (p : Phase) : p ∈ phases := by cases p <;> decide
theorem commands_complete (c : Command) : c ∈ commands := by cases c <;> decide
theorem phases_unique : phases.Nodup := by decide
theorem commands_unique : commands.Nodup := by decide

-- The signed fixture settles ordinal 2 first. Run the ordinary continuation
-- through the fused resume/infer and the provider response before observing it.
def checkpoints (cancel : Bool) : Option (List (String × Turn)) := do
  let advance := fun (s : Turn) (c : Command) (src : Source) (ordinal : Nat) =>
    step s c ⟨src, s.epoch, ordinal, ⟨true, true, true, true, some .committed⟩⟩
  let s ← advance ⟨.ready, 0, 0, []⟩ .infer .worker 0
  let s ← advance s .tools .provider 0
  let s ← advance s .tool .worker 1
  let dispatched ← advance s .tool .worker 2
  let active ← if cancel then advance dispatched .cancel_tool .operator 0 else pure dispatched
  let partialTurn ← advance active .settle_one .runner 2
  let last ← if cancel then advance partialTurn .cancel .runner 1 else do
    let ready ← advance partialTurn .resume .runner 1
    let inferring ← advance ready .infer .worker 0
    advance inferring .complete .provider 0
  return [("dispatch", dispatched)] ++ (if cancel then [("interrupt", active)] else []) ++
    [("settle", partialTurn), ("finish", last)]

def rows : List (Phase × Command × Kind × Phase) :=
  phases.flatMap fun p => commands.filterMap fun c =>
    (edge p c).map fun e => (p, c, e.kind, e.to)

end AgentTurn
