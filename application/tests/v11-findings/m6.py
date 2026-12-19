"""Check logical-age cuts and exact source/TLC paired envelopes.

Logical commands use an external epoch to enumerate offers. The projected
physical key contains only the watermark and live slots/permits, plus that
external epoch to distinguish the finite harness's command alphabets.
"""
from collections import namedtuple
from functools import lru_cache
from itertools import product

PARAMS = ((1, 0, 1), (2, 1, 3), (2, 1, 4))
BAD = (2, 1, 2)
ONE, EXACT, WIDE = PARAMS
STATUS = {name: i for i, name in enumerate(('fresh', 'cancelled', 'processed'))}
REPLY = {name: i for i, name in enumerate((
    'none', 'advanced', 'first', 'duplicate', 'blockedCancelled', 'cancelled',
    'tooLate', 'emitted', 'noPermit', 'stale', 'probeStatus none',
    'probeStatus fresh', 'probeStatus cancelled', 'probeStatus processed',
))}
REQUEST = {name: i for i, name in enumerate(('begin', 'cancel', 'emit', 'probe'), 1)}
ACTION = dict(advance='Advance', begin='Begin', cancel='Cancel', emit='Emit', probe='Probe',
              beginCurrent='BeginCurrent', emitClaimed='EmitClaimed')


def label(mode, params):
    return f'{mode}-{params[0]}-{params[1]}-{params[2]}'

def invariants(mode, params):
    if mode == 'unfenced':
        return ('TypeOK',)
    base = ('TypeOK', 'DepositSafety')
    return base if mode == 'alias' or params == BAD else (*base, 'LogicalEvidence')



VARIANTS = {
    label(mode, p): (dict(H=str(p[0]), D=str(p[1]), M=str(p[2]), Mode=f'"{mode}"'),
                     invariants(mode, p))
    for mode, p in [('plant', ONE), ('plant', EXACT),
                    *(('modular', p) for p in (*PARAMS, BAD)),
                    ('alias', EXACT), ('unfenced', ONE)]
}

Carrier = namedtuple('Carrier', 'epoch watermark statuses permits emissions attributed')


def carrier(node):
    return Carrier(node['epoch'], node['watermark'], tuple(node['statuses']), tuple(node['permits']),
                   tuple(node['emissions']), tuple(node['attributed']))


def require(condition, why):
    if not condition:
        raise ValueError(f'M6 {why}')


def action_code(command):
    cmd, g, _ = command
    if cmd == 'advance':
        require(g == -1, 'advance has a generation address')
        return 0
    if cmd == 'beginCurrent':
        require(g == -1, 'unfenced beginCurrent has a generation address')
        return 1
    if cmd == 'emitClaimed':
        require(g >= 0, 'negative unfenced attribution')
        return 4 * g + 3
    require(g >= 0, 'negative request address')
    return 4 * g + REQUEST[cmd]


@lru_cache(maxsize=8)
def physical(graph):
    """Deduplicate graph bookkeeping once, without deduplicating paired commands."""
    index, states, numbers, incoming = {}, [], {}, {}
    actions = {}
    for id_, node in graph.nodes.items():
        s = carrier(node)
        num = index.setdefault(s, len(states))
        if num == len(states):
            states.append(s)
        numbers[id_] = num
        cmd, addr, obs = node['cmd'], node['g'], node['obs']
        if id_ != graph.initial:
            edge = (cmd, addr, obs)
            incoming[id_] = edge
            actions[edge] = 'Crash' if obs == 'none' else ACTION[cmd]
    edges = set()
    for source, destination, action in graph.edges:
        event = incoming[destination]
        if action != actions[event]:
            raise ValueError(f'M6 action/observation mismatch at {destination}')
        edges.add((numbers[source], event, numbers[destination]))
    require(edges, 'empty physical edge set')
    return states, edges


def projected(s, h, m, plant):
    n = s.epoch
    slots = (zip(reversed(s.statuses[n-h:n]), reversed(s.permits[n-h:n])) if plant
             else zip(s.statuses, s.permits))
    code = n * m + ((n - 1) % m if plant else s.watermark)
    for status, permit in slots:
        code = code * 6 + 2 * STATUS[status] + int(permit)
    return code


@lru_cache(maxsize=10)
def edge_codes(graph, p, mode):
    h, _, m = p
    states, edges = physical(graph)
    if mode == 'unfenced':
        cap = h + 3
        base = cap + 3
        slot_radix = base**cap
        radix = (cap + 1) * 4 * slot_radix
        keys = []
        for s in states:
            require(s.statuses[0] in ('fresh', 'processed') and len(s.attributed) <= cap,
                    'unexpected unfenced slot or attribution length')
            attributed = 0
            for g in s.attributed:
                require(0 <= g <= cap + 1, 'unfenced attribution exceeds the test envelope')
                attributed = attributed * base + g + 1
            keys.append((4 * s.epoch + 2 * (s.statuses[0] == 'processed') + s.permits[0])
                        * slot_radix + attributed)
    else:
        keys = [projected(s, h, m, mode == 'plant') for s in states]
        radix = (h + 4) * m * 6**h
    require(all(0 <= k < radix for k in keys), 'packed state is outside its radix')
    result = set()
    codes = {}
    for src, event, dst in edges:
        enc = codes.get(event)
        if enc is None:
            enc = action_code(event), REPLY[event[2]]
            require(enc[0] < 32, 'packed command exceeds its radix')
            codes[event] = enc
        cmd, reply = enc
        result.add(((keys[src] * 32 + cmd) * 14 + reply) * radix + keys[dst])
    return sorted(result)


def plant_graph(graphs, p):
    return graphs[label('plant', ONE if p[0] == 1 else EXACT)]


def paired(graphs):
    rows = {}
    for p in (*PARAMS, BAD):
        rows[label('plant', p)] = edge_codes(plant_graph(graphs, p), p, 'plant')
        key = label('modular', p)
        rows[key] = edge_codes(graphs[key], p, 'modular')
    for mode, p in (('alias', EXACT), ('unfenced', ONE)):
        key = label(mode, p)
        rows[key] = edge_codes(graphs[key], p, mode)
    return rows


def run(graph, script, starts=None):
    """Follow actual labelled edges for the addressed command and reply branch."""
    cut = {graph.initial} if starts is None else set(starts)
    replies, cuts, nodes = [], [], []
    for item in script:
        cmd, addr, *selector = item
        crash = bool(selector and selector[0])
        label_ = 'Crash' if crash else ACTION[cmd]
        matches = {
            dst: n['obs'] for src in cut for dst, action in graph.out[src]
            if action == label_ and (n := graph.nodes[dst])['cmd'] == cmd and n['g'] == addr
            and (n['obs'] == 'none') == crash
        }
        actual = set(matches.values())
        require(len(actual) == 1, f'{cmd}({addr}) crash={crash}: missing or nondeterministic outcome {actual}')
        reply = actual.pop()
        witnessed = graph.endpoints([(label_, reply)], starts=cut, metadata=dict(cmd=cmd, g=addr))
        cut = set(matches)
        require(cut == witnessed, f'{cmd}({addr}): edge and paired word disagree')
        physical_cut = {carrier(graph.nodes[x]) for x in cut}
        require(len(physical_cut) == 1, f'{cmd}({addr}): multiple physical successors')
        replies.append(reply)
        cuts.append(cut)
        nodes.append(physical_cut.pop())
    return replies, cuts, nodes


def b(g): return ('begin', g)
def c(g): return ('cancel', g)
def e(g): return ('emit', g)
def p(g): return ('probe', g)


A = ('advance', -1)
B = ('beginCurrent', -1)
E = ('emitClaimed', 0)


def crash(command):
    return (*command, True)


def live(h, n, g):
    return g < n <= g + h


def age_class(h, d, n, g):
    if g >= n:
        return 3
    age = n - 1 - g
    if age < h:
        return 0
    return 1 if age < h + d else 2


def offer_checks(g, h, d):
    states, edges = physical(g)
    commands = [set() for _ in states]
    for i, (cmd, g, _), _ in edges:
        commands[i].add((cmd, g))
    classes = set()
    permission_exact = future_fresh = live_exact = advance_at_cap = True
    for i, s in enumerate(states):
        allowed = {A}
        future_fresh &= h <= s.epoch
        for g in range(s.epoch + 2):
            kind = age_class(h, d, s.epoch, g)
            classes.add(kind)
            live_exact &= live(h, s.epoch, g) == (g < s.epoch and s.epoch - 1 - g < h)
            if kind in (0, 1):
                allowed.update((cmd, g) for cmd in REQUEST)
            if kind == 3 and g < len(s.statuses):
                future_fresh &= s.statuses[g] == 'fresh' and not s.permits[g] and s.emissions[g] == 0
        permission_exact &= commands[i] == allowed
        if s.epoch == h + 3:
            advance_at_cap &= A in commands[i]
    require(any(s.epoch == h + 3 for s in states), 'logical cap was never reached')
    return [k in classes for k in range(4)], live_exact, future_fresh, permission_exact, advance_at_cap


def all_credits(graphs, emission):
    for params in (ONE, EXACT):
        states, edges = physical(plant_graph(graphs, params))
        for i, (_, g, o), j in edges:
            s, t = states[i], states[j]
            for k in range(params[0] + 3):
                before = (s.statuses[k] == 'fresh') + (emission and s.permits[k])
                after = (t.statuses[k] == 'fresh') + (emission and t.permits[k])
                event = g == k and o == ('emitted' if emission else 'first')
                if event + after > before:
                    return False
    return True


def has(graph, cut, command):
    return any((graph.nodes[dst]['cmd'], graph.nodes[dst]['g']) == command
               for src in cut for dst, _ in graph.out[src])


def reachable(graph, starts):
    seen, queue = set(starts), list(starts)
    for src in queue:
        for dst, _ in graph.out[src]:
            if dst not in seen:
                seen.add(dst)
                queue.append(dst)
    return seen


def crash_pairs(codes, p):
    radix = (p[0] + 4) * p[2] * 6**p[0]
    return {i // radix // 14 for i in codes} == {i // radix // 14 for i in codes if i // radix % 14 == 0}


def observe(graphs):
    plant = plant_graph(graphs, EXACT)
    one = plant_graph(graphs, ONE)
    good = graphs[label('modular', EXACT)]
    bad = graphs[label('modular', BAD)]
    alias = graphs[label('alias', EXACT)]
    unfenced = graphs[label('unfenced', ONE)]
    out = {}
    checks = [offer_checks(plant_graph(graphs, params), *params[:2]) for params in (ONE, EXACT)]
    classes, live_exact, future_fresh, permissions, cap = zip(*checks, strict=True)
    out['m6-live-and-offer'] = dict(params=[list(x) for x in PARAMS], classes=[classes[0], classes[1], classes[1]],
                                   liveExact=all(live_exact), futureFresh=all(future_fresh),
                                   permissionExact=all(permissions), advanceAtCap=cap[1])

    rows = paired(graphs)
    equality = {p_: rows[label('plant', p_)] == rows[label('modular', p_)] for p_ in (*PARAMS, BAD)}
    script = [b(0), A, p(0), crash(A)]
    reply, _, ps = run(plant, script)
    mod_reply, _, ms = run(good, script)
    out['m6-paired-refinement'] = dict(equal=[equality[x] for x in PARAMS],
        crashPaired=[crash_pairs(rows[label('modular', x)], x) for x in PARAMS], word=reply,
        modularWord=mod_reply, wordProjectionEqual=projected(ps[-1], 2, 3, True) == projected(ms[-1], 2, 3, False))

    script = [b(1), A, c(1), e(1), e(1), A, e(1)]
    reply, _, ps = run(plant, script)
    mod_reply, _, _ = run(good, script)
    retry, _, _ = run(plant, [b(1), e(1), b(1), e(1)])
    out['m6-once-and-retained-permit'] = dict(word=reply, modularWord=mod_reply, emissions=ps[-1].emissions[1],
        retainedPermit=ps[1].permits[1], retry=retry, atMostOneFirst=all_credits(graphs, False),
        atMostOneEmit=all_credits(graphs, True))

    reply, _, ps = run(one, [c(0), b(0)])
    t = ps[-1]
    out['m6-fresh-cancel'] = dict(word=reply, status=t.statuses[0], permit=t.permits[0], emissions=t.emissions[0])

    reply, _, ps = run(plant, [c(1), A, crash(b(1)), b(1), A])
    out['m6-cancel-persists'] = dict(word=reply, statuses=[s.statuses[1] for s in ps],
        liveAtRetry=live(2, ps[2].epoch, 1), evicted=1 + 2 < ps[-1].epoch, emissions=ps[-1].emissions[1])

    reply, _, ps = run(plant, [b(0), b(1), c(1), e(1), e(1)])
    fresh, _, fs = run(plant, [c(1)])
    out['m6-late-cancel'] = dict(word=reply, beforePermits=list(ps[1].permits[:2]),
        afterPermits=list(ps[2].permits[:2]), beforeStatuses=list(ps[1].statuses[:2]),
        afterStatuses=list(ps[2].statuses[:2]), emissions=list(ps[-1].emissions[:2]),
        freshReply=fresh, freshStatus=fs[-1].statuses[1], freshPermit=fs[-1].permits[1])

    reply, cuts, ps = run(plant, [b(0), A, e(0), p(0), A])
    future = reachable(plant, cuts[1])
    out['m6-eviction-no-emit'] = dict(word=reply, ghostPermit=ps[1].permits[0],
        staleUnchanged=ps[1] == ps[2] == ps[3], tooOldPermitted=has(plant, cuts[-1], e(0)),
        reusedResidue=(ps[-1].epoch - 1) % EXACT[2] == 0,
        permanentlyEvicted=all(2 < plant.nodes[id_]['epoch'] for id_ in future),
        noLaterEmission=all(plant.nodes[id_]['emissions'][0] == ps[1].emissions[0] for id_ in future))

    script = [b(0), crash(e(0)), e(0)]
    reply, _, ps = run(plant, script)
    mod_reply, _, ms = run(good, script)
    prior, _, before_after = run(plant, [b(0), e(0), b(1), crash(p(1))])
    before, after = before_after[-2:]
    t, u = ps[-1], ms[-1]
    out['m6-crash-clears-volatile'] = dict(word=reply, modularWord=mod_reply, epoch=t.epoch,
        status=t.statuses[0], emissions=t.emissions[0],
        projectedEndpoint=projected(t, 2, 3, True) == projected(u, 2, 3, False), priorWord=prior,
        beforePermits=list(before.permits[:2]), afterPermits=list(after.permits[:2]),
        retainedCounts=list(after.emissions[:2]), durableUnchanged=(before.epoch, before.statuses, before.emissions)
        == (after.epoch, after.statuses, after.emissions))

    script = [A, b(2), e(0)]
    pw, cuts, ps = run(plant, script)
    gw, _, gs = run(good, script)
    bw, _, bs = run(bad, script)
    out['m6-stale-wrap-threshold'] = dict(plantWord=pw, goodWord=gw, badWord=bw, plantEmissions=ps[-1].emissions[0],
         staleAdmitted=has(plant, cuts[1], e(0)), live=live(2, ps[1].epoch, 0),
         encodedEqual=[0 == 2 % x[2] for x in (EXACT, BAD)], prefixProjectionEqual=[
             projected(ps[1], 2, x[2], True) == projected(ss[1], 2, x[2], False)
             for x, ss in ((EXACT, gs), (BAD, bs))],
         newestPermits=[gs[1].permits[0], gs[-1].permits[0], bs[1].permits[0], bs[-1].permits[0]],
         envelopeMatches=[equality[EXACT], equality[BAD]])

    _, pc, ps = run(plant, [A, A])
    aw, _, az = run(alias, [A, A, p(0)])
    lw, _, lz = run(alias, [A, A, p(3)])
    awc, _, _ = run(alias, [A, A, crash(p(0))])
    out['m6-unpromised-alias'] = dict(epoch=ps[-1].epoch,
        logicalPermission=[has(plant, pc[-1], p(g)) for g in (0, 3)], encodedEqual=0 == 3 % EXACT[2],
        aliasedWord=aw, liveWord=lw, aliasedCrashWord=awc,
        projectionEqual=projected(ps[-1], 2, 3, True) == projected(az[1], 2, 3, False) and az[-1] == lz[-1])

    uw, _, us = run(unfenced, [B, A, E])
    fw, _, _ = run(plant, [b(0), A, e(0)])
    out['m6-unfenced-post-eviction'] = dict(word=uw, fencedWord=fw, evicted=not live(1, us[1].epoch, 0),
        carriedPermit=us[1].permits[0], attributed=list(us[-1].attributed))
    uw, _, us = run(unfenced, [B, E, A, B, E])
    out['m6-unfenced-duplicate'] = dict(word=uw, firstAttribution=list(us[1].attributed),
        permits=[s.permits[0] for s in us[1:]], attributed=list(us[-1].attributed))

    def public(word):
        return ['none' if x == 'first' else x for x in word]

    compatible = []
    steps = [b(0), A, p(0)]
    target = ['none', 'advanced', 'probeStatus none']
    for choices in product((False, True), repeat=3):
        reply, _, states = run(plant, [crash(cmd) if wipe else cmd for cmd, wipe in zip(steps, choices, strict=True)])
        if public(reply) == target:
            compatible.append((reply, states[-1]))
    require(len(compatible) == 2, 'expected two fixed-controller histories through the public cut')
    raw, end = zip(*compatible, strict=True)
    out['m6-evicted-public-belief'] = dict(raw=list(raw), public=[public(w) for w in raw],
        historical=[s.statuses[0] for s in end], projectionEqual=len({projected(s, 2, 3, True) for s in end}) == 1,
        compatibleCount=len(end), definiteProcessed=all(s.statuses[0] == 'processed' for s in end),
        definiteUnprocessed=all(s.statuses[0] != 'processed' for s in end),
        evictedUnknown=all(2 < s.epoch for s in end))
    return out
