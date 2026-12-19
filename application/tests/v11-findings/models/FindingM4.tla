--------------------------- MODULE FindingM4 ---------------------------
EXTENDS Naturals, Sequences

CONSTANT EndpointOnly
VARIABLES contents, residual, cmd, obs, parity

Resources == 1..3
Stores == BOOLEAN \X BOOLEAN \X BOOLEAN
Ids == {"left", "right", "leftAgain"}

WriteAt(q) == [coord |-> q, writes |-> TRUE, scope |-> {q}]
ReadAt(q, claim) == [coord |-> q, writes |-> FALSE, scope |-> claim]
Pending(id) == WriteAt(IF id = "right" THEN 2 ELSE 1)
RunNames == {"independentWrite", "leftRead", "wholeLeft", "wholeIndependent"}
RunActivity(name) ==
  CASE name = "independentWrite" -> WriteAt(3)
    [] name = "leftRead" -> ReadAt(1, {1})
    [] name = "wholeLeft" -> ReadAt(1, Resources)
    [] name = "wholeIndependent" -> ReadAt(3, Resources)

QueueIds(q) == {q[i] : i \in 1..Len(q)}
Update(a, s) == IF a.writes THEN [s EXCEPT ![a.coord] = TRUE] ELSE s
Reply(a, s) == <<s[a.coord]>>
SameEndpoint(a, b, s) == Update(b, Update(a, s)) = Update(a, Update(b, s))
Commutes(a, b, s) ==
  /\ SameEndpoint(a, b, s)
  /\ Reply(a, s) = Reply(a, Update(b, s))
  /\ Reply(b, Update(a, s)) = Reply(b, s)

Allowed(a, q) ==
  \A id \in QueueIds(q), s \in Stores:
    IF EndpointOnly THEN SameEndpoint(a, Pending(id), s)
    ELSE Commutes(a, Pending(id), s)

Observation(tag, name, word) == [tag |-> tag, name |-> name, reply |-> word]
Mark(name, observation) ==
  /\ cmd' = name
  /\ obs' = observation
  /\ parity' = ~parity

Init ==
  /\ contents = <<FALSE, FALSE, FALSE>>
  /\ residual = <<>>
  /\ cmd = ""
  /\ obs = Observation("init", "", <<>>)
  /\ parity = FALSE

Defer(id) ==
  /\ id \notin QueueIds(residual)
  /\ residual' = Append(residual, id)
  /\ UNCHANGED contents
  /\ Mark(id, Observation("unknown", id, <<>>))

Run(name) ==
  LET a == RunActivity(name) IN
    /\ contents' = Update(a, contents)
    /\ UNCHANGED residual
    /\ Mark(name, Observation("ran", name, Reply(a, contents)))

Room == Len(residual) < 2
Permitted(name) == Allowed(RunActivity(name), residual)
DeferLeft == Room /\ Defer("left")
DeferRight == Room /\ Defer("right")
DeferLeftAgain == Room /\ Defer("leftAgain")
RunIndependent == Permitted("independentWrite") /\ Run("independentWrite")
RunLeftRead == Permitted("leftRead") /\ Run("leftRead")
RunWholeLeft == Permitted("wholeLeft") /\ Run("wholeLeft")
RunWholeIndependent == Permitted("wholeIndependent") /\ Run("wholeIndependent")

Settle ==
  /\ Len(residual) > 0
  /\ LET id == Head(residual)
         a == Pending(id)
     IN /\ residual' = Tail(residual)
        /\ contents' = Update(a, contents)
        /\ Mark(id, Observation("settled", "", Reply(a, contents)))

Next ==
  \/ DeferLeft
  \/ DeferRight
  \/ DeferLeftAgain
  \/ RunIndependent
  \/ RunLeftRead
  \/ RunWholeLeft
  \/ RunWholeIndependent
  \/ Settle

Shape ==
  /\ contents \in Stores
  /\ Len(residual) <= 2
  /\ QueueIds(residual) \subseteq Ids
  /\ Len(residual) = 2 => residual[1] # residual[2]
  /\ parity \in BOOLEAN
  /\ CASE obs.tag = "init" -> cmd = "" /\ obs.name = "" /\ obs.reply = <<>>
       [] obs.tag = "unknown" ->
            /\ cmd \in Ids /\ obs.name = cmd /\ obs.reply = <<>>
            /\ Len(residual) > 0 /\ residual[Len(residual)] = cmd
       [] obs.tag = "ran" ->
            /\ cmd \in RunNames /\ obs.name = cmd /\ obs.reply \in {<<FALSE>>, <<TRUE>>}
            /\ LET a == RunActivity(cmd) IN a.coord \in a.scope
       [] obs.tag = "settled" ->
            /\ cmd \in Ids /\ obs.name = "" /\ obs.reply \in {<<FALSE>>, <<TRUE>>}
            /\ cmd \notin QueueIds(residual)
       [] OTHER -> FALSE

\* Run preserves the queue, so its destination still identifies every completion
\* it crossed. This invariant deliberately does not use the variant's guard.
SafeRuns ==
  obs.tag = "ran" =>
    \A id \in QueueIds(residual), s \in Stores:
      Commutes(RunActivity(cmd), Pending(id), s)
=============================================================================
