"""Compare reached SharedRank cuts; no progress is inferred from polling."""

VARIANTS: dict[str, tuple[dict[str, str], tuple[str, ...]]] = {
    "stable": ({"Restores": "FALSE"}, ("TypeOK", "TruthfulStop", "StableRankBound")),
    # Intentionally omit the bound here; the restoring cut must be reachable.
    "restoring": ({"Restores": "TRUE"}, ("TypeOK", "TruthfulStop")),
}

RIGHT_DEFER = ("RightDefer", "deferred")
PEER = ("RightDeliver", "delivered")
LEFT_DEFER = ("LeftDefer", "deferred")
PREPARE = ("LeftPrepare", "prepared")
FINISH = ("LeftFinish", "finished")
PORTS = {a: port for port, pairs in (("right", (RIGHT_DEFER, PEER)),
                                    ("left", (LEFT_DEFER, PREPARE, FINISH))) for a, _ in pairs}
REPLIES = dict((RIGHT_DEFER, PEER, LEFT_DEFER, PREPARE, FINISH))
SUPPLIED = {PREPARE[0], FINISH[0]}


def _project(s):
    return [s["gate"], s["leftDone"], s["peerBit"]]


def _mem(s):
    return [s["leftMem"], s["peerMem"]]


def _rank(s):
    return 0 if s["leftDone"] else 2 if s["gate"] else 1


def _stop(s):
    return s["phase"] == "stop" and s["leftDone"]


def _cut(g, word, starts=None):
    ends = g.endpoints(word, starts=starts)
    if len(ends) != 1:
        raise ValueError(f"Expected one M3 endpoint for {word!r}, got {len(ends)}")
    return next(iter(ends))


def _reachable(g, start):
    seen, todo = {start}, [start]
    while todo:
        for dest, _ in g.out.get(todo.pop(), ()):
            if dest not in seen:
                seen.add(dest)
                todo.append(dest)
    return [g.nodes[n] for n in seen]


def _same_cut(a, b):
    return (_project(a), _mem(a), a["phase"], a["leftSupplies"]) == (
        _project(b), _mem(b), b["phase"], b["leftSupplies"])


def _edges(g):
    # Neither parity nor last-command/observation metadata is a cut projection.
    for src, s in g.nodes.items():
        by_phase = {"right": {RIGHT_DEFER, PEER},
                    "left": {LEFT_DEFER, PREPARE if s["gate"] else FINISH},
                    "stop": set()}
        pairs = {(a, g.nodes[d]["obs"]) for d, a in g.out.get(src, ())}
        if pairs != by_phase[s["phase"]]:
            raise ValueError(f"M3 wrong addressed reply menu at {src}: {pairs!r}")
    for src, dest, action in g.edges:
        s, t = g.nodes[src], g.nodes[dest]
        port = PORTS[action]
        expected_count = min(8, s["leftSupplies"] + (action in SUPPLIED))
        if (s["phase"] != port or t["cmd"] != port or t["obs"] != REPLIES[action]
                or t["leftSupplies"] != expected_count or s["parity"] == t["parity"]):
            raise ValueError(f"M3 malformed addressed edge {src} -> {dest} ({action})")
        yield s, t, action


def _admitted(s, t):
    # rely g = [g, false], including the identity reply at both gates.
    return t["gate"] == s["gate"] or not t["gate"]


def _rank_law(edges, rely):
    return all(
        _rank(t) < _rank(s) if a in SUPPLIED else
        _rank(t) <= _rank(s) if PORTS[a] == "left" or rely(s, t) else True
        for s, t, a in edges if not s["leftDone"]
    )


def _left_safe(edges):
    # The four left cells are precisely (gate, done, done) for the two gates.
    return all(t["leftMem"] == t["leftDone"] and (
        _admitted(s, t) if PORTS[a] == "left" else
        t["leftDone"] == s["leftDone"] and t["leftMem"] == s["leftMem"]
    ) for s, t, a in edges)


def _right_safe(edges):
    # Every Boolean peer cell is included, but outgoing guarantee and other-port
    # isolation still need to hold independently of that cell coverage.
    return all(type(t["peerBit"]) is bool and type(t["peerMem"]) is bool and (
        _admitted(s, t) if PORTS[a] == "right" else
        t["peerBit"] == s["peerBit"] and t["peerMem"] == s["peerMem"]
    ) for s, t, a in edges)


def observe(graphs):
    stable, restoring = graphs["stable"], graphs["restoring"]
    stable_edges, restoring_edges = list(_edges(stable)), list(_edges(restoring))
    start = stable.nodes[stable.initial]
    reduced_id = _cut(stable, [PEER])
    reduced = stable.nodes[reduced_id]
    finished_id = _cut(stable, [FINISH], {reduced_id})
    finished = stable.nodes[finished_id]
    frames = [start, reduced, finished]
    after_peer_id = _cut(restoring, [PEER])
    prepared_id = _cut(restoring, [PREPARE], {after_peer_id})
    restored_id = _cut(restoring, [PEER], {prepared_id})
    prepared, restored = restoring.nodes[prepared_id], restoring.nodes[restored_id]
    # Preparation is physically the same left edge in either variant, but the
    # stable scheduler never presents a left offer while the gate is true.
    supported_edges = stable_edges + [e for e in restoring_edges if e[2] in {PREPARE[0], RIGHT_DEFER[0]}]
    narrow = lambda s, t: s["gate"] == t["gate"]
    widened_edges = stable_edges + restoring_edges

    starts = [stable.initial, reduced_id]
    ranks = [_rank(stable.nodes[n]) for n in starts]
    pending = [
        [s["leftSupplies"] - stable.nodes[n]["leftSupplies"] for s in _reachable(stable, n)
         if not s["leftDone"]]
        for n in starts
    ]
    stop_words = [[PEER, FINISH], [FINISH]]
    stop_ends = [stable.nodes[_cut(stable, w, {n})] for n, w in zip(starts, stop_words)]
    if not all(map(_stop, stop_ends)):
        raise ValueError("M3 discharge control did not reach a truthful stop")

    prefixes = [[PEER] + [PREPARE, PEER] * k for k in (0, 1, 2, 8)]
    counterexamples = [restoring.nodes[_cut(restoring, w)] for w in prefixes]
    stable_matches = [any(not stable.nodes[n]["leftDone"] for n in stable.endpoints(w))
                      for w in prefixes]

    deferral_words = [[RIGHT_DEFER] * 8, [LEFT_DEFER] * 8]
    deferred = [stable.nodes[_cut(stable, w, {n})] for n, w in zip(starts, deferral_words)]
    peer_deferred = restoring.nodes[_cut(restoring, [RIGHT_DEFER], {prepared_id})]
    if (_project(peer_deferred) != _project(prepared) or peer_deferred["phase"] != prepared["phase"]
            or peer_deferred["leftMem"] != prepared["leftMem"]):
        raise ValueError("M3 right deferral changed plant state or routed to the left memory")

    return {
        "m3-local-cert": dict(
            checkerAccepted=_rank_law(supported_edges, _admitted),
            narrowCheckerAccepted=_rank_law(supported_edges, narrow),
            restoringCheckerAccepted=_rank_law(widened_edges, lambda _s, _t: True),
            safeLeft=_left_safe(supported_edges), safeRight=_right_safe(supported_edges),
            peerCovered=_admitted(start, reduced), narrowPeerCovered=narrow(start, reduced),
            restoringPeerCovered=_admitted(prepared, restored),
            restorationRanks=[_rank(prepared), _rank(restored)],
            leftDrops=[_rank(prepared) < _rank(restoring.nodes[after_peer_id]),
                       _rank(finished) < _rank(reduced)],
        ),
        "m3-peer-rank-drop": dict(
            states=[_project(s) for s in frames], localMemories=[_mem(s) for s in frames],
            offers=[s["phase"] for s in frames], ranks=[_rank(s) for s in frames],
            supplies=[s["leftSupplies"] for s in frames], truthfulStop=_stop(finished),
        ),
        "m3-supply-bound": dict(
            initialRanks=ranks, pendingMax=list(map(max, pending)),
            boundHolds=[all(k < rank for k in counts) for rank, counts in zip(ranks, pending)],
            finalSupplies=[s["leftSupplies"] - stable.nodes[n]["leftSupplies"]
                           for n, s in zip(starts, stop_ends)],
        ),
        "m3-restoring-rely": dict(
            supplied=[s["leftSupplies"] for s in counterexamples],
            ranks=[_rank(s) for s in counterexamples],
            pending=[not s["leftDone"] for s in counterexamples],
            peerBits=[s["peerBit"] for s in counterexamples], stablePending=stable_matches,
            stableOverBound=any(k >= ranks[0] for k in pending[0]),
        ),
        "m3-offer-not-supply": dict(
            offers=[stable.nodes[n]["phase"] for n in starts],
            deferrals=[len(w) for w in deferral_words],
            unchanged=[_same_cut(stable.nodes[n], s) for n, s in zip(starts, deferred)],
            supplies=[s["leftSupplies"] for s in deferred], positiveSupplies=finished["leftSupplies"],
            rightDeferralMemory=[prepared["peerMem"], peer_deferred["peerMem"]],
        ),
    }
