"""Read exact durable-loss cuts from the two bounded TLC graphs."""

VARIANTS: dict[str, tuple[dict[str, str], tuple[str, ...]]] = {
    'atomic': ({'Atomic': 'TRUE'}, ('StructureSafety', 'AtomicJournal')),
    'split': ({'Atomic': 'FALSE'}, ('StructureSafety',)),
}

ENV = frozenset(('Idle', 'Commit', 'Append', 'Replace', 'Truncate', 'Loss',
                 'Fence', 'Drain', 'Join', 'Inspect', 'ReceiptRetired', 'ReceiptCurrent'))
REPLACEMENT = ('replacement', 'journalIdentity', 'covered', 'record', 'localMemo', 'liveAtCut')


def require(ids, description):
    if not ids:
        raise ValueError(f'M2: no reachable endpoint for {description!r}')
    return ids


def unique(values, description):
    values = iter(values)
    first, *rest = values
    if any(other != first for other in rest):
        raise ValueError(f'M2: multiple values for {description!r}: {first!r}, {rest!r}')
    return first


def follow(g, word, starts=None):
    """Return reached physical node ids and the actual ordered replies."""
    ids = {g.initial} if starts is None else starts
    history = []
    for cmd, reply in word:
        ids = require(g.endpoints([(cmd, reply)], ids), (cmd, reply))
        history.append(unique((g.nodes[n]['obs'] for n in ids), (cmd, reply)))
    return ids, history


def public_cut(g, history):
    """Public compatibility excludes controller commands and hides env event names."""
    ids = {g.initial}
    for reply in history:
        ids = {d for n in ids for d, a in g.out.get(n, ())
               if a in ENV and g.nodes[d]['obs'] == reply}
    return require(ids, history)


def project(g, ids, view):
    return unique((view(g.nodes[n]['plant']) for n in require(ids, 'projection')), 'projection')


def bitset(g, ids):
    return sorted({g.nodes[n]['plant']['committed'] for n in require(ids, 'effect spectrum')})


def worlds(g, ids):
    """Partition in false/true order; the caller requires both via projections."""
    return [{n for n in ids if g.nodes[n]['plant']['committed'] == b} for b in (False, True)]


def field(g, groups, name):
    return [project(g, ids, lambda p: p[name]) for ids in groups]


def negative_truth(g, ids):
    return all(not g.nodes[n]['plant']['committed'] for n in require(ids, 'negative truth'))


def enabled(g, ids, action):
    return unique((any(a == action for _, a in g.out.get(n, ()))
                   for n in require(ids, action)), action)


def reply_of(g, ids, action):
    dest = require({d for n in ids for d, a in g.out.get(n, ()) if a == action}, action)
    return unique((g.nodes[n]['obs'] for n in dest), action)


def future(g, starts):
    seen = set(require(starts, 'fenced future'))
    work = list(starts)
    while work:
        for dst, action in g.out.get(work.pop(), ()):
            if action in ENV and dst not in seen:
                seen.add(dst)
                work.append(dst)
    return seen


def validate_edges(g):
    expected = ENV | {'RedeemRetired', 'RedeemCurrent'}
    actual = {action for _, _, action in g.edges}
    if actual != expected:
        raise ValueError(f'M2: missing or unrecognized actions: {actual ^ expected}')
    for src, dst, action in g.edges:
        before, after = g.nodes[src], g.nodes[dst]
        if after['command'] != action or after['parity'] == before['parity']:
            raise ValueError(f'M2: lost edge metadata on {action}')
        p, q = before['plant'], after['plant']
        if p['fenced'] and (not q['fenced'] or p['committed'] != q['committed']):
            raise ValueError(f'M2: {action} changed the fenced effect or removed the fence')
        if p['replacement'] and (not q['replacement'] or p['liveAtCut'] != q['liveAtCut']):
            raise ValueError(f'M2: {action} rewrote the replacement cut')
        if p['pending'] != q['pending'] and (action != 'RedeemCurrent' or not before['permitted']['current']):
            raise ValueError(f'M2: {action} changed pending without current permission')


def observe(graphs: dict[str, 'Graph']) -> dict[str, dict]:
    atomic, split = graphs['atomic'], graphs['split']
    for g in (atomic, split):
        validate_edges(g)

    quiet = [('Idle', ['quiet']), ('Commit', ['quiet'])]
    fence = [('Fence', ['fenced'])]
    drain = [('Drain', ['drained'])]
    replace = [('Replace', ['cut'])]
    retired = [('ReceiptRetired', ['receipt', 'retired'])]
    closed = [('Inspect', ['journal', True, True, False, True])]
    recorded = [('Inspect', ['journal', True, True, True, True])]

    lost, loss_history = zip(*(follow(atomic, [('Loss', ['cut']), edge]) for edge in quiet))
    replacement = [project(atomic, ids, lambda p: [p[k] for k in REPLACEMENT]) for ids in lost]
    before_fence = [follow(atomic, [edge])[0] for edge in quiet]
    fence_witnesses, fence_history = zip(*(follow(atomic, [edge, *fence]) for edge in quiet))
    fence_belief = public_cut(atomic, fence_history[0])
    fence_groups = worlds(atomic, fence_belief)
    drain_witnesses, drain_history = zip(*(follow(atomic, [edge, *fence, *drain]) for edge in quiet))
    drain_belief = public_cut(atomic, drain_history[0])
    drain_groups = worlds(atomic, drain_belief)
    joined = [reply_of(atomic, ids, 'Join') for ids in drain_groups]
    joined_cuts, suffixes = zip(*(follow(atomic, [*drain, ('Join', reply)], ids)
                                  for ids, reply in zip(fence_witnesses, joined, strict=True)))
    negative_join = public_cut(atomic, drain_history[0] + [joined[0]])

    _, closed_history = follow(atomic, fence + drain + replace + closed)
    atomic_absence = public_cut(atomic, closed_history)
    record_cut, record_history = follow(atomic, [quiet[1], *fence, *drain, *replace, *recorded])
    gap_path = fence + drain + [('Truncate', ['cut']), ('Inspect', ['journal', True, False, False, True])]
    _, gap_history = follow(atomic, [quiet[1], *gap_path])
    gap_belief = public_cut(atomic, gap_history)

    open_inspect = [('Inspect', ['journal', True, True, False, False])]
    open_worlds, open_history = zip(*(follow(atomic, [*replace, edge, *open_inspect]) for edge in quiet))
    open_belief = public_cut(atomic, open_history[0])
    late_drain, late_history = zip(*(follow(atomic, fence + drain + open_inspect, ids)
                                     for ids in open_worlds))

    split_path = fence + drain + replace + closed
    _, split_history = follow(split, [quiet[1], *split_path])
    split_belief = public_cut(split, split_history)
    same_atomic_belief = public_cut(atomic, split_history)
    _, append_history = follow(split, [quiet[1], ('Append', ['quiet']), *fence, *drain, *replace, *recorded])

    retired_cut, retired_history = follow(atomic, [quiet[1], *fence, *drain, *replace, *retired])
    retired_belief = public_cut(atomic, retired_history)
    current_belief = public_cut(atomic, retired_history[:-1] + [['receipt', 'current']])
    rejected_cut, rejected_replies = follow(atomic, [('RedeemRetired', ['rejected'])], retired_cut)
    accepted_cut, accepted_replies = follow(atomic, [('RedeemCurrent', ['accepted'])], retired_cut)
    old_plant = project(atomic, retired_cut, lambda p: p)
    rejected_plant = project(atomic, rejected_cut, lambda p: p)
    accepted_plant = project(atomic, accepted_cut, lambda p: p)

    return {
        'm2-live-loss': {
            'history': loss_history[0], 'replacement': replacement[0],
            'sameReplacement': replacement[0] == replacement[1], 'oldPeerLive': field(atomic, lost, 'live'),
            'pending': field(atomic, lost, 'pending'), 'committed': field(atomic, lost, 'committed'),
            'negativeAtZero': [negative_truth(atomic, ids) for ids in lost],
        },
        'm2-fence-retrospective': {
            'history': fence_history[0], 'committed': bitset(atomic, fence_belief),
            'live': field(atomic, fence_groups, 'live'), 'fenced': field(atomic, fence_groups, 'fenced'),
            'negativeTruth': [negative_truth(atomic, ids) for ids in fence_groups],
        },
        'm2-drain-retrospective': {
            'history': drain_history[0], 'committed': bitset(atomic, drain_belief),
            'quiescent': [not p for p in field(atomic, drain_groups, 'live')], 'joinReplies': joined,
        },
        'm2-fence-future': {
            'history': fence_history[0], 'fencedCommitted': field(atomic, fence_witnesses, 'committed'),
            'commitEnabled': [enabled(atomic, ids, 'Commit') for ids in fence_witnesses],
            'futureCommitted': [bitset(atomic, future(atomic, ids)) for ids in fence_witnesses],
            'continuations': list(suffixes),
        },
        'm2-authoritative-negative': {
            'history': drain_history[0], 'joinBeforeFence': [enabled(atomic, ids, 'Join') for ids in before_fence],
            'joinWhileLive': [enabled(atomic, ids, 'Join') for ids in fence_witnesses], 'joined': joined,
            'negativeTruth': [negative_truth(atomic, ids) for ids in joined_cuts],
            'negativeJustified': negative_truth(atomic, negative_join),
        },
        'm2-atomic-journal': {
            'history': closed_history, 'committed': bitset(atomic, atomic_absence),
            'negativeJustified': negative_truth(atomic, atomic_absence),
            'priorCommitInspection': record_history[-1],
            'priorCommitRecord': project(atomic, record_cut, lambda p: p['record']),
        },
        'm2-coverage-gap': {
            'history': gap_history, 'committed': bitset(atomic, gap_belief),
            'negativeJustified': negative_truth(atomic, gap_belief),
            'sameJournal': project(atomic, gap_belief, lambda p: p['journalIdentity']),
            'covered': project(atomic, gap_belief, lambda p: p['covered']),
            'closedAtCut': not project(atomic, gap_belief, lambda p: p['liveAtCut']),
            'localMemo': project(atomic, gap_belief, lambda p: p['localMemo']),
            'record': project(atomic, gap_belief, lambda p: p['record']),
        },
        'm2-no-quiescence': {
            'history': open_history[0], 'committed': bitset(atomic, open_belief),
            'attestations': [project(atomic, ids, lambda p: [p['journalIdentity'], p['covered']])
                             for ids in open_worlds],
            'liveAtCut': field(atomic, open_worlds, 'liveAtCut'), 'liveAfterDrain': field(atomic, late_drain, 'live'),
            'liveAtCutAfterDrain': field(atomic, late_drain, 'liveAtCut'),
            'postDrainJournal': [history[-1] for history in late_history],
            'negativeJustified': negative_truth(atomic, open_belief),
        },
        'm2-split-append': {
            'history': split_history, 'splitCommitted': bitset(split, split_belief),
            'atomicCommitted': bitset(atomic, same_atomic_belief),
            'splitNegativeJustified': negative_truth(split, split_belief),
            'atomicNegativeJustified': negative_truth(atomic, same_atomic_belief),
            'splitAfterAppend': append_history[-1],
        },
        'm2-retired-fact': {
            'history': retired_history, 'retiredCommitted': bitset(atomic, retired_belief),
            'retiredPending': field(atomic, [retired_belief], 'pending'),
            'historicalTruth': all(bitset(atomic, retired_belief)), 'currentCommitted': bitset(atomic, current_belief),
            'currentPending': field(atomic, worlds(atomic, current_belief), 'pending'),
        },
        'm2-retired-redeem': {
            'history': retired_history, 'pendingAtReceipt': old_plant['pending'],
            'retiredPermitted': unique((atomic.nodes[n]['permitted']['retired'] for n in retired_cut), 'retired permit'),
            'retiredReply': rejected_replies[-1], 'retiredUnchanged': rejected_plant == old_plant,
            'pendingAfterRetired': rejected_plant['pending'],
            'currentPermitted': unique((atomic.nodes[n]['permitted']['current'] for n in retired_cut), 'current permit'),
            'currentReply': accepted_replies[-1], 'pendingAfterCurrent': accepted_plant['pending'],
            'dischargedAfter': [not p['pending'] for p in (rejected_plant, accepted_plant)],
        },
    }
