"""Observe the M1 cuts in action-labelled TLC graphs, not scenario summaries."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from run import Graph


def _variant(mode, *invariants, weak=False, did=False, flight=False):
    return (
        {"Mode": f'"{mode}"', "Weak": str(weak).upper(),
         "ReadDid": str(did).upper(), "ReadFlight": str(flight).upper()},
        ("TypeOK", *invariants),
    )


VARIANTS: dict[str, tuple[dict[str, str], tuple[str, ...]]] = {
    "start-strong": _variant("start", "GuardedNotice", "StartReady"),
    "start-weak": _variant("start", "StartReady", weak=True),
    "read-live": _variant("readback", "ReadSettles", flight=True),
    "read-empty": _variant("readback", "ReadSettles"),
    "read-done": _variant("readback", "ReadSettles", did=True),
    "remote": _variant("remote", "RemoteJoinSound"),
    "split-join": _variant("split-join", "SplitJoinSound"),
}


def _only(ids):
    if len(ids) != 1:
        raise ValueError(f"expected a unique cut, reached {len(ids)} endpoints: {ids}")
    return next(iter(ids))


def _path(g, actions, replies):
    starts = {g.initial}
    word = []
    ready = []
    for action, reply in zip(actions, replies, strict=True):
        ready.append(all(any(label == action for _, label in g.out.get(node, ()))
                         for node in starts))
        starts = g.endpoints([(action, reply)], starts=starts)
        word.append(g.nodes[_only(starts)]["obs"])
    return word, _only(starts), all(ready)


def _public_endpoints(g, actions, word, project):
    starts = {g.initial}
    for action, reply in zip(actions, word, strict=True):
        starts = {dst for node in starts for dst, label in g.out.get(node, ())
                  if label == action and project(g.nodes[dst]["obs"]) == reply}
    if not starts:
        raise ValueError(f"public word has no compatible endpoint: {word}")
    return starts


def _truth(plant):
    joined = plant["joined"] and plant["fenced"]
    return [joined and not plant["effect"], joined and plant["effect"]]


def _belief(g, endpoints):
    truth = [_truth(g.nodes[node]["plant"]) for node in endpoints]
    return [all(row[i] for row in truth) for i in range(2)]


def _visible_join(reply, hidden):
    return reply if reply in ("joinedCommitted", "joinedNotCommitted") else hidden


def _join_stop(reply):
    return {"joinedCommitted": "committed", "joinedNotCommitted": "notCommitted"}[reply]


def _start_stop(reply):
    return "attemptNotStarted" if reply == "notStarted" else "observe"


def _start_cases(strong, weak):
    observe, launch = "StartObserve", "StartLaunch"
    notice = (observe, "notStarted")
    earlier = (observe, "earlierCommit")
    started = (launch, "launched")
    word, node, _ = _path(strong, [observe], [notice[1]])
    plant = strong.nodes[node]["plant"]
    _, after_launch, _ = _path(strong, [launch, observe], [started[1], earlier[1]])
    post_launch_notice = bool(strong.endpoints([started, notice]))
    persists = strong.nodes[after_launch]["plant"]["launched"] and all(
        not g.nodes[src]["plant"]["launched"] or g.nodes[dst]["plant"]["launched"]
        for g in (strong, weak) for src, dst, _ in g.edges)
    guarded = dict(word=word, launched=plant["launched"], attemptNotStarted=not plant["launched"],
                   stop=_start_stop(word[-1]), nextObserveReady=plant["observeOpen"],
                   postLaunchNotice=post_launch_notice, launchPersists=persists)

    word, node, _ = _path(strong, [observe, observe], [earlier[1], notice[1]])
    plant = strong.nodes[node]["plant"]
    prior = dict(word=word, launched=plant["launched"], earlierCommit=plant["earlier"],
                 stop=_start_stop(word[-1]), attemptNotStarted=not plant["launched"],
                 operationNotCommitted=not plant["earlier"])

    word, node, _ = _path(weak, [launch, observe], [started[1], notice[1]])
    plant = weak.nodes[node]["plant"]
    weakened = dict(word=word, strongReachable=post_launch_notice,
                    weakReachable=bool(weak.endpoints([started, notice])),
                    launched=plant["launched"], stop=_start_stop(word[-1]),
                    stopSafeAt2=not plant["launched"])
    return {"m1-guarded-nonstart": guarded, "m1-prior-attempt": prior,
            "m1-weak-launch-guard": weakened}


def _readback(g, quiescent):
    nodes = g.nodes
    root = nodes[g.initial]["plant"]
    if not root["waiting"] or root["inFlight"] == quiescent:
        raise ValueError(f"wrong readback premise: {root}")
    rows = []
    for dst, label in g.out.get(g.initial, ()):
        reply = nodes[dst]["obs"]
        st = nodes[dst]["plant"]
        if (label != "Readback" or st["waiting"] or st["inFlight"]
                or reply != ("readbackDone" if root["did"] else "readbackNotDone")):
            raise ValueError(f"invalid readback edge: {nodes[dst]}")
        did = st["did"]
        rows.append(dict(reply=reply, settled=did, truth=[not did, did, not st["waiting"]],
                         canRead=any(a == "Readback" for _, a in g.out.get(dst, ())),
                         stop="done" if reply == "readbackDone" else
                         ("notDone" if quiescent else "unknown")))
    if not rows:
        raise ValueError("readback not ready at its waiting state")
    return sorted(rows, key=lambda row: row["settled"])


def _remote(g):
    actions = ["RemoteDispatch", *(["RemotePoll"] * 3)]
    private, ends = [], []
    for before, join in (("waiting", "joinedNotCommitted"), ("completed", "joinedCommitted")):
        inputs = ["sent", before, "none", join]
        word, end, _ = _path(g, actions, inputs)
        before_loss = g.nodes[_only(g.endpoints(zip(actions[:2], inputs[:2])))]["plant"]
        after_loss = g.nodes[_only(g.endpoints(zip(actions[:3], inputs[:3])))]["plant"]
        if before_loss["wire"] != ("receipt" if before == "completed" else "pending"):
            raise ValueError("recipient completion/deferral did not produce the expected wire cut")
        if after_loss != {**before_loss, "wire": "idle"}:
            raise ValueError("remote loss did not clear only the local wire")
        private.append(word)
        ends.append(end)

    def local(reply):
        return "sent" if reply == "sent" else "quiet"

    def visible(reply):
        return _visible_join(reply, local(reply))

    local_word, other = [[local(reply) for reply in word] for word in private]
    if local_word != other:
        raise ValueError("local-only words differ")
    visible_words = [[visible(reply) for reply in word] for word in private]
    if visible_words[0] == visible_words[1]:
        raise ValueError("visible recipient join did not separate the branches")
    hidden = _public_endpoints(g, actions, local_word, local)
    if not set(ends) <= hidden:
        raise ValueError("remote local belief lost one exact cut")
    cut_truth = [_truth(g.nodes[node]["plant"]) for node in ends]
    local_justifies = _belief(g, hidden)
    visible_justifies = [_belief(g, _public_endpoints(g, actions, word, visible))
                         for word in visible_words]
    if any(g.nodes[node]["phase"] != len(actions) or g.out.get(node) for node in hidden):
        raise ValueError("remote cut does not reach the four-tick guessing stop")
    stop = _only({g.nodes[node]["plant"]["control"] for node in hidden})
    report_index = ("notCommitted", "committed").index(stop)
    return dict(privateWords=private, localWord=local_word, visibleWords=visible_words,
                cutTruth=cut_truth, localJustifies=local_justifies,
                visibleJustifies=visible_justifies, stop=stop,
                stopSafeAt4=local_justifies[report_index])


def _split(g):
    actions = ["SplitGrant", "SplitDispatch", "SplitCommit", "SplitFence", "SplitFence", "SplitJoin"]
    private, ends, ready = [], [], []
    for before, join in (("waiting", "joinedNotCommitted"), ("applied", "joinedCommitted")):
        inputs = ["granted", "dispatched", before, "none", "fenced", join]
        word, end, is_ready = _path(g, actions, inputs)
        pending = g.nodes[_only(g.endpoints(zip(actions[:3], inputs[:3])))]["plant"]
        lost = g.nodes[_only(g.endpoints(zip(actions[:4], inputs[:4])))]["plant"]
        fenced = g.nodes[_only(g.endpoints(zip(actions[:5], inputs[:5])))]["plant"]
        if not pending["wire"] or pending["fenced"] or pending["joined"]:
            raise ValueError("split pre-loss cut is not pending and unfenced")
        if lost != {**pending, "wire": False} or fenced != {**lost, "fenced": True}:
            raise ValueError("split loss or fence changed more than its own boundary")
        if g.out.get(end):
            raise ValueError("split controller offered another command after the authoritative stop")
        private.append(word)
        ends.append(end)
        ready.append(is_ready)

    def visible(reply):
        return _visible_join(reply, "none")

    def mask(_reply):
        return "none"

    public = [[visible(reply) for reply in word] for word in private]
    masked_word, other = [[mask(reply) for reply in word] for word in private]
    if masked_word != other:
        raise ValueError("masked split words differ")
    masked = _public_endpoints(g, actions, masked_word, mask)
    if not set(ends) <= masked:
        raise ValueError("masked split belief lost one exact cut")
    return dict(privateWords=private, publicWords=public, maskedWord=masked_word,
                cutTruth=[_truth(g.nodes[node]["plant"]) for node in ends],
                maskedJustifies=_belief(g, masked),
                visibleJustifies=[_belief(g, _public_endpoints(g, actions, word, visible))
                                  for word in public],
                readyAlong=ready, stops=[_join_stop(word[-1]) for word in public])


def observe(graphs: dict[str, Graph]) -> dict[str, dict]:
    for label, g in graphs.items():
        if any(g.nodes[dst]["cmd"] != action or g.nodes[src]["edge"] == g.nodes[dst]["edge"]
               for src, dst, action in g.edges):
            raise ValueError(f"{label}: lost paired-edge metadata")
    results = _start_cases(graphs["start-strong"], graphs["start-weak"])
    live = _readback(graphs["read-live"], False)
    results["m1-live-readback"] = dict(rows=live,
        commonTruth=[all(row["truth"][i] for row in live) for i in range(3)])
    results["m1-quiescent-readback-control"] = dict(
        fromAbsent=_readback(graphs["read-empty"], True),
        fromDone=_readback(graphs["read-done"], True))
    results["m1-public-counterexample"] = _remote(graphs["remote"])
    results["m1-authoritative-stop"] = _split(graphs["split-join"])
    return results
