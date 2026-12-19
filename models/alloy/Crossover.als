module Crossover

// All relations are snapshots, not Alloy temporal variables. No safety property
// is a global fact: each command supplies precisely the premises it needs.
sig Owner, Recipient, Generation {}
sig Operation {
  owner: one Owner,
  parent: lone Operation,
  recipient: one Recipient
}
sig Attempt {
  op: one Operation,
  actor: one Owner,
  token: one Generation,
  target: one Recipient
}
sig Effect { by: one Attempt }
abstract sig State {
  current: Operation -> lone Generation,
  admitted: set Attempt,
  effects: set Effect,
  acknowledgements: set Attempt,
  selected: Operation -> lone Attempt,
  first: Operation -> lone Attempt,
  reservations: Operation -> lone Generation
}
one sig Before, After extends State {}

// A child is a distinct operation of its parent; it carries its own owner.
pred nested {
  no iden & ^parent
  all c: Operation | some c.parent implies c.owner != c.parent.owner
}
pred authority[a: Attempt, s: State] {
  a.actor = a.op.owner
  a.token = a.op.(s.current)
}
pred addressed[a: Attempt] { a.target = a.op.recipient }
pred admit[a: Attempt] {
  authority[a, Before]
  addressed[a]
  After.admitted = Before.admitted + a
}
pred admitWithoutOwner[a: Attempt] {
  a.token = a.op.(Before.current)
  addressed[a]
  After.admitted = Before.admitted + a
}
pred admitWithoutGeneration[a: Attempt] {
  a.actor = a.op.owner
  addressed[a]
  After.admitted = Before.admitted + a
}
assert AdmittedHasAuthority {
  all a: Attempt | (no Before.admitted and admit[a]) implies
    all x: After.admitted | authority[x, Before]
}
run AuthorizedAdmission { some a: Attempt | no Before.admitted and admit[a] }
  for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
check AdmittedHasAuthority
  for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run WrongOwnerAdmission {
  some a: Attempt | no Before.admitted and admitWithoutOwner[a] and not authority[a, Before]
} for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run StaleGenerationAdmission {
  some a: Attempt | no Before.admitted and some a.op.(Before.current)
    and admitWithoutGeneration[a] and not authority[a, Before]
} for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int

assert AdmittedTargetsOwnRecipient {
  all a: Attempt | admit[a] implies
    all x: After.admitted - Before.admitted | x.target = x.op.recipient
}
check AdmittedTargetsOwnRecipient
  for exactly 2 Owner, exactly 2 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run MixedRecipientAdmissions {
  some disj a, b: Attempt | {
    a.op != b.op
    a.target != b.target
    authority[b, Before]
    addressed[b]
    Before.admitted = b
    admit[a]
  }
} for exactly 2 Owner, exactly 2 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run WrongRecipientAdmission {
  some a: Attempt | {
    authority[a, Before]
    no Before.admitted
    After.admitted = Before.admitted + a
    not addressed[a]
  }
} for exactly 2 Owner, exactly 2 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int

// A physical effect identifies its actual applying attempt. A deduplication
// acknowledgement and the independently chosen winner are not such evidence.
pred recordPhysical[o: Operation, e: Effect] {
  e in Before.effects
  e.by.op = o
  addressed[e.by]
  no o.(Before.first)
  After.first = Before.first + o -> e.by
}
pred firstBacked[s: State] {
  all o: Operation, a: o.(s.first) |
    some e: s.effects | e.by = a and a.op = o and e.by.target = o.recipient
}
assert RecordedFirstIsPhysical {
  all o: Operation, e: Effect |
    (firstBacked[Before] and recordPhysical[o, e] and After.effects = Before.effects)
      implies firstBacked[After]
}
run PhysicalFirst {
  some disj a, retry: Attempt, e: Effect | {
    a.op = retry.op
    e.by = a
    Before.effects = e
    retry in Before.acknowledgements
    Before.selected = a.op -> retry
    no Before.first
    recordPhysical[a.op, e]
    After.effects = Before.effects
    a.op.(After.first) = a
    firstBacked[After]
  }
} for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
check RecordedFirstIsPhysical
  for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run AcknowledgementIsNotFirst {
  some disj a, retry: Attempt, e: Effect | {
    a.op = retry.op
    e.by = a
    Before.effects = e
    retry in Before.acknowledgements
    Before.selected = a.op -> retry
    After.first = a.op -> retry
    After.effects = Before.effects
    not firstBacked[After]
  }
} for exactly 2 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 2 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int

// Each direct child may hold one reservation. Capacity is two per parent.
// Allocation and refund are atomic snapshot updates; no scheduling is modeled.
fun children[p: Operation]: set Operation { { c: Operation | c.parent = p } }
pred capacity[s: State] {
  all p: Operation | #(children[p] & s.reservations.Generation) <= 2
}
pred grant[c: Operation, g: Generation] {
  some c.parent
  no c.(Before.reservations)
  #(children[c.parent] & Before.reservations.Generation) < 2
  After.reservations = Before.reservations + c -> g
}
pred refund[c: Operation, g: Generation] {
  After.reservations = Before.reservations - c -> g
}
assert GrantPreservesCapacity {
  all c: Operation, g: Generation |
    (capacity[Before] and grant[c, g]) implies capacity[After]
}
assert RefundPreservesOtherGenerations {
  all c: Operation, g: Generation |
    (refund[c, g] and some c.(Before.reservations) and g != c.(Before.reservations))
      implies c.(After.reservations) = c.(Before.reservations)
}
run NestedGrant {
  nested
  some disj p, c, sibling: Operation, g: Generation | {
    c.parent = p
    sibling.parent = p
    some sibling.(Before.reservations)
    capacity[Before]
    grant[c, g]
    capacity[After]
  }
} for exactly 3 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 3 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
check GrantPreservesCapacity
  for exactly 3 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 3 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
check RefundPreservesOtherGenerations
  for exactly 3 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 3 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
pred regranted[c: Operation, old, fresh: Generation] {
  some c.parent
  old != fresh
  // Old grant, removal, and replacement; other children's credit is unchanged.
  let earlier = (Before.reservations - c -> Generation) + c -> old,
      released = earlier - c -> old | {
    c.earlier = old
    no c.released
    #(children[c.parent] & released.Generation) < 2
    Before.reservations = released + c -> fresh
  }
}
run DelayedRefundAfterRegrant {
  some c: Operation, old, fresh: Generation | {
    regranted[c, old, fresh]
    refund[c, old]
    c.(After.reservations) = fresh
  }
} for exactly 3 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 3 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run UnguardedOldRefund {
  some c: Operation, old, fresh: Generation | {
    regranted[c, old, fresh]
    // Mutant removes by child alone, ignoring the supplied old generation.
    After.reservations = Before.reservations - c -> Generation
    no c.(After.reservations)
  }
} for exactly 3 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 3 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
run GrantWithoutCapacity {
  some disj p, c1, c2, c3: Operation, g: Generation | {
    c1.parent = p and c2.parent = p and c3.parent = p
    some c1.(Before.reservations) and some c2.(Before.reservations)
    no c3.(Before.reservations)
    capacity[Before]
    After.reservations = Before.reservations + c3 -> g
    not capacity[After]
  }
} for exactly 3 Owner, exactly 1 Recipient, exactly 2 Generation, exactly 4 Operation, exactly 2 Attempt, exactly 1 Effect, 4 Int
