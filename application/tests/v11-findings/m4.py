"""Observe named M4 words in the baseline and endpoint-only TLC graphs."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from run import Graph

VARIANTS: dict[str, tuple[dict[str, str], tuple[str, ...]]] = {
    "baseline": ({"EndpointOnly": "FALSE"}, ("Shape", "SafeRuns")),
    # Only the baseline's reply-sensitive safety restriction is relaxed.
    "endpoint-only": ({"EndpointOnly": "TRUE"}, ("Shape",)),
}

_DEFERS = {"DeferLeft": "left", "DeferRight": "right", "DeferLeftAgain": "leftAgain"}
_RUNS = {
    "RunIndependent": "independentWrite",
    "RunLeftRead": "leftRead",
    "RunWholeLeft": "wholeLeft",
    "RunWholeIndependent": "wholeIndependent",
}


def _check_queue_edges(g: Graph) -> None:
    """Audit actual FIFO changes separately from named observation words."""
    for src, dst, action in g.edges:
        before, after = g.nodes[src], g.nodes[dst]
        queue, command = before["residual"], after["cmd"]
        if action in _DEFERS:
            good = (command == _DEFERS[action] and after["residual"] == queue + [command]
                    and after["contents"] == before["contents"])
        elif action == "Settle":
            good = bool(queue) and command == queue[0] and after["residual"] == queue[1:]
        elif action in _RUNS:
            good = command == _RUNS[action] and after["residual"] == queue
        else:
            raise ValueError(f"M4 unexpected action label {action!r}")
        if not good:
            raise ValueError(f"M4 invalid FIFO edge {src} --{action}--> {dst}")
        if after["parity"] == before["parity"]:
            raise ValueError(f"M4 edge parity did not toggle on {action}: {src} to {dst}")


def _follow(g: Graph, start: str, action: str, command: str, tag: str, reply: list[bool]) -> str:
    obs = dict(tag=tag, name="" if tag == "settled" else command, reply=reply)
    ends = g.endpoints([(action, obs)], starts={start})
    if len(ends) != 1:
        raise ValueError(f"M4 expected one {action}/{command}/{obs} at {start}, found {ends}")
    end, = ends
    if g.nodes[end]["cmd"] != command:
        raise ValueError(f"M4 {action} at {start} used {g.nodes[end]['cmd']!r}, not {command!r}")
    return end


def _cut(g: Graph, second: str) -> str:
    left = _follow(g, g.initial, "DeferLeft", "left", "unknown", [])
    command = _DEFERS[second]
    return _follow(g, left, second, command, "unknown", [])


def _run(g: Graph, start: str, action: str, reply: list[bool]) -> str:
    return _follow(g, start, action, _RUNS[action], "ran", reply)


def _settle(g: Graph, start: str, command: str, reply: list[bool]) -> str:
    return _follow(g, start, "Settle", command, "settled", reply)


def _runs(g: Graph, start: str, action: str) -> bool:
    return any(label == action for _, label in g.out.get(start, ()))


def _reply(g: Graph, state: str) -> list[bool]:
    return g.nodes[state]["obs"]["reply"]


def _contents(g: Graph, state: str) -> list[bool]:
    return g.nodes[state]["contents"]


def _scopes(g: Graph, state: str) -> list[list[str]]:
    # These residual identities name their point scopes; leftAgain is a
    # second occurrence of the very same left-scoped activity.
    return [["left" if id_ == "leftAgain" else id_] for id_ in g.nodes[state]["residual"]]


def _orders(g: Graph, cut: str, second: str, second_reply: list[bool]) -> dict:
    a = _run(g, cut, "RunIndependent", [False])
    a_l = _settle(g, a, "left", [False])
    a_l_r = _settle(g, a_l, second, second_reply)
    l = _settle(g, cut, "left", [False])
    l_r = _settle(g, l, second, second_reply)
    l_r_a = _run(g, l_r, "RunIndependent", [False])
    return dict(
        actionFirst=dict(contents=_contents(g, a_l_r), action=_reply(g, a),
                         residuals=[_reply(g, a_l), _reply(g, a_l_r)]),
        residualsFirst=dict(contents=_contents(g, l_r_a), action=_reply(g, l_r_a),
                            residuals=[_reply(g, l), _reply(g, l_r)]),
    )


def observe(graphs: dict[str, Graph]) -> dict[str, dict]:
    baseline, mutant = graphs["baseline"], graphs["endpoint-only"]
    _check_queue_edges(baseline)
    _check_queue_edges(mutant)
    cut = _cut(baseline, "DeferRight")
    duplicate_cut = _cut(baseline, "DeferLeftAgain")
    weak_cut = _cut(mutant, "DeferRight")
    write = _run(baseline, cut, "RunIndependent", [False])
    whole_independent = _run(baseline, cut, "RunWholeIndependent", [False])
    drained = _settle(baseline, cut, "left", [False])
    late_read = _run(baseline, drained, "RunLeftRead", [True])

    early_read = _run(mutant, weak_cut, "RunLeftRead", [False])
    read_then_settle = _settle(mutant, early_read, "left", [False])
    weak_drained = _settle(mutant, weak_cut, "left", [False])
    settle_then_read = _run(mutant, weak_drained, "RunLeftRead", [True])
    _run(mutant, weak_cut, "RunWholeLeft", [False])

    before_runs = _runs(baseline, cut, "RunLeftRead")
    return {
        "m4-disjoint-commutation": dict(
            distinct=_orders(baseline, cut, "right", [False]),
            sameResource=_orders(baseline, duplicate_cut, "leftAgain", [True]),
        ),
        "m4-two-residuals": dict(
            before=_contents(baseline, cut), after=_contents(baseline, write), reply=_reply(baseline, write),
            beforeScopes=_scopes(baseline, cut), afterScopes=_scopes(baseline, write),
        ),
        "m4-observation-conflict": dict(
            baselineRuns=before_runs, endpointOnlyRuns=_runs(mutant, weak_cut, "RunLeftRead"),
            readFirst=dict(contents=_contents(mutant, read_then_settle), read=_reply(mutant, early_read),
                           settled=_reply(mutant, read_then_settle)),
            settleFirst=dict(contents=_contents(mutant, settle_then_read), read=_reply(mutant, settle_then_read),
                             settled=_reply(mutant, weak_drained)),
        ),
        "m4-whole-resource-conflict": dict(
            conflictingRuns=_runs(baseline, cut, "RunWholeLeft"),
            endpointOnlyConflictingRuns=_runs(mutant, weak_cut, "RunWholeLeft"),
            independentRuns=_runs(baseline, cut, "RunWholeIndependent"),
            reply=_reply(baseline, whole_independent), contents=_contents(baseline, whole_independent),
            beforeScopes=_scopes(baseline, cut), afterScopes=_scopes(baseline, whole_independent),
        ),
        "m4-selective-drain": dict(
            beforeRuns=before_runs, settled=_reply(baseline, drained), read=_reply(baseline, late_read),
            beforeRead=_contents(baseline, drained), afterRead=_contents(baseline, late_read),
            beforeScopes=_scopes(baseline, drained), afterScopes=_scopes(baseline, late_read),
        ),
    }
