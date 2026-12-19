"""Compare the reached mixed-policy handoff cuts and supplied rank suffix."""

VARIANTS: dict[str, tuple[dict[str, str], tuple[str, ...]]] = {
    "old": ({"Policy": '"old"', "Omit": '"neither"'}, ("FlightShape",)),
    "unknown": ({"Policy": '"unknown"', "Omit": '"neither"'},
                ("FlightShape", "UnknownSafety", "CutCoverage")),
    "omit-false": ({"Policy": '"unknown"', "Omit": '"false"'},
                  ("FlightShape", "UnknownSafety")),
    "omit-true": ({"Policy": '"unknown"', "Omit": '"true"'},
                 ("FlightShape", "UnknownSafety")),
    # This graph intentionally does not assume GuessTruth.
    "guess": ({"Policy": '"guess"', "Omit": '"neither"'}, ("FlightShape",)),
    "continue": ({"Policy": '"continue"', "Omit": '"neither"'}, ("FlightShape",)),
    "rank": ({"Policy": '"rank"', "Omit": '"neither"'}, ("RankSafety",)),
}

BITS = (False, True)


def require(condition, reason):
    if not condition:
        raise ValueError(f"M5: {reason}")


def only(items, reason):
    rows = list(items)
    require(len(rows) == 1, f"expected one {reason}, got {len(rows)}")
    return rows[0]


def step(graph, start, action, reply):
    return only(graph.endpoints([(action, reply)], starts={start}), f"{action}/{reply} edge")


def cuts(graph):
    endpoints = graph.endpoints([("Prepare", "cut")])
    require(endpoints and {n for n, _ in graph.out[graph.initial]} == endpoints,
            "prepare must reach just its public cut")
    rows = [only((n for n in endpoints if graph.nodes[n]["did"] is b), f"pending {b}")
            for b in BITS]
    require(set(rows) == endpoints, "prepare has an extra endpoint")
    for n in rows:
        require(graph.nodes[n]["phase"] == "pending" and graph.nodes[n]["cmd"] == "prepare",
                "cut is not an actual old preparation")
    return rows


def replies(graph, start, service):
    return [(dest, graph.nodes[dest]["obs"]) for dest, action in graph.out.get(start, ())
            if action == service]


def sole_new_service(graph, start):
    n = step(graph, start, "NewService", "newAck")
    require(graph.out[start] == [(n, "NewService")], "replacement has a different or extra row")
    require(graph.nodes[n]["cmd"] == "service" and graph.nodes[n]["phase"] == "settled",
            "acknowledgement did not deliver and settle")
    return n


def truth(node, move):
    if node["phase"] != "settled":
        return False
    if move == "stopUnknown":
        return True
    if move == "stopFalse":
        return node["did"] is False
    if move == "stopTrue":
        return node["did"] is True
    return False


def report(graph, starts):
    outcomes = [sole_new_service(graph, start) for start in starts]
    nodes = [graph.nodes[n] for n in outcomes]
    for n, node in zip(outcomes, nodes):
        require(node["move"].startswith("stop") and not graph.out.get(n),
                "stopping policy does not stop after service")
    require([node["did"] for node in nodes] == [graph.nodes[s]["did"] for s in starts],
            "stopping policy changed the hidden bit")
    return (outcomes, {"replies": [[node["obs"]] for node in nodes],
                       "moves": [[node["move"]] for node in nodes],
                       "truthful": [[truth(node, node["move"])] for node in nodes]})


def old_offer(node):
    return {"oldServiceFalse": ["oldService", False],
            "oldServiceTrue": ["oldService", True]}[node["move"]]


def certificate(graph, starts):
    covered = [graph.nodes[start]["member"] for start in starts]
    retained = []
    for start, member in zip(starts, covered):
        if member:
            dest = sole_new_service(graph, start)
            node = graph.nodes[dest]
            retained.append(node["member"] and truth(node, node["move"]) and not graph.out.get(dest))
    return covered, retained


def paired_service(graph, starts):
    pending_rows, settled_rows, preserves, truth_table = [], [], [], []
    for b, start in zip(BITS, starts):
        first = sole_new_service(graph, start)
        pending_rows.append([graph.nodes[first]["obs"]])
        preserve = graph.nodes[first]["did"] is b
        # Explore the entire reachable settled cycle, not just one extra reply.
        seen = set()
        current = first
        settled_replies = set()
        while current not in seen:
            seen.add(current)
            dest = sole_new_service(graph, current)
            settled_replies.add(graph.nodes[dest]["obs"])
            preserve = preserve and graph.nodes[dest]["did"] is b
            require(graph.nodes[current]["move"] == "service", "settled cycle did not offer service")
            current = dest
        require(current == first, "settled service did not revisit the first reached settled cut")
        settled_rows.append(sorted(settled_replies))
        preserves.append(preserve)
        truth_table.append([truth(graph.nodes[first], m) for m in ("stopFalse", "stopTrue")])
    return {"pendingRows": pending_rows, "settledRows": settled_rows,
            "preservesBits": preserves, "settledTruth": truth_table}


def suffix(graph, start):
    def visit(node, ancestors):
        require(node not in ancestors, "stopping/blocked suffix contains a cycle")
        result = {()}
        for dest, _ in graph.out.get(node, ()):
            result.update((graph.nodes[dest]["obs"],) + word
                          for word in visit(dest, ancestors | {node}))
        return result

    return sorted(visit(start, set()))


def name_suffix(words, ack_public=False):
    return [[("oldAck" if ack_public and obs == "newAck" else obs) for obs in word]
            for word in words]


def transfer(graph):
    start = graph.initial
    cut = step(graph, start, "RightDelivered", "rightDelivered")
    fin = step(graph, cut, "LeftFinished", "leftFinished")
    s, c, f = (graph.nodes[n] for n in (start, cut, fin))
    require(s["phase"] == "first" and c["phase"] == "addressed" and
            f["phase"] == "transferredStop" and not graph.out.get(fin),
            "rank cut did not transfer from the old policy and stop at finish")
    require(c["supplies"] == s["supplies"] == 0,
            "peer delivery was counted as addressed-left supply")
    old_rows = sorted((action, graph.nodes[dest]["obs"]) for dest, action in graph.out[start])
    require(old_rows == [("LeftDeferred", "leftDeferred"), ("LeftPrepared", "leftPrepared"),
                         ("RightDeferred", "rightDeferred"), ("RightDelivered", "rightDelivered")],
            "old neutral reception was artificially restricted to the peer port")
    step(graph, cut, "LeftDeferred", "leftDeferred")
    # Explore all reached pending prefixes, including actual repeatable deferrals.
    pending_one_supply = False
    pending, visited = [cut], {cut}
    while pending:
        here = pending.pop()
        node = graph.nodes[here]
        pending_one_supply |= node["supplies"] - c["supplies"] == 1
        for dest, action in graph.out.get(here, ()):
            target = graph.nodes[dest]
            require(action in {"LeftDeferred", "LeftFinished"} and
                    target["cmd"] == node["move"] == c["move"],
                    "replacement did not keep its addressed-left command")
            require(target["supplies"] - node["supplies"] == int(action == "LeftFinished"),
                    "deferral or finish was counted incorrectly")
            if not target["leftDone"] and dest not in visited:
                visited.add(dest)
                pending.append(dest)

    def plant(n):
        return [n["gate"], n["leftDone"], n["peerBit"]]

    def memory(n):
        return [n["leftMem"], n["peerMem"], n["sched"]]

    def rank(n):
        return 0 if n["leftDone"] else 2 if n["gate"] else 1

    covered = (c["leftMem"] is c["leftDone"] and
               all(type(c[k]) is bool for k in ("gate", "leftDone", "leftMem", "peerBit", "peerMem")))
    return {"oldCommand": c["cmd"], "history": [c["obs"]], "shared": [c["gate"]],
            "cut": [plant(c)], "boot": [memory(c)], "covered": [covered],
            "ranks": [rank(s), rank(c), rank(f)], "replacementCommand": c["move"],
            "allowed": sorted(graph.nodes[dest]["obs"] for dest, _ in graph.out[cut]),
            "pendingOneSupply": pending_one_supply, "finish": [plant(f)],
            "finishedMemory": [memory(f)], "finishSupply": [f["supplies"] - c["supplies"] == 1],
            "finalMove": [f["move"]], "finalTruth": [f["move"] == "stopDone" and f["leftDone"]]}


def observe(graphs):
    old, unknown, guess, cont = (graphs[v] for v in ("old", "unknown", "guess", "continue"))
    old_starts, new_starts, guess_starts, cont_starts = map(cuts, (old, unknown, guess, cont))
    old_nodes = [old.nodes[n] for n in old_starts]
    boot_nodes = [unknown.nodes[n] for n in new_starts]
    certs = [certificate(unknown, new_starts)]
    for v in ("omit-false", "omit-true"):
        graph = graphs[v]
        starts = cuts(graph)
        for key in ("obs", "busy", "seen", "move", "did"):
            require([graph.nodes[n][key] for n in starts] == [node[key] for node in boot_nodes],
                    "certificate omission changed the public or physical cut")
        certs.append(certificate(graph, starts))
    require([node["obs"] for node in old_nodes] == [node["obs"] for node in boot_nodes] and
            [node["busy"] for node in old_nodes] == [node["busy"] for node in boot_nodes],
            "old path and replacement were not compared at the same public/shared cuts")
    cut_case = {"history": [only({node["obs"] for node in old_nodes}, "common cut reply")],
                "busy": [node["busy"] for node in old_nodes],
                "oldMemory": [node["oldMem"] for node in old_nodes],
                "oldOffers": [old_offer(node) for node in old_nodes],
                "boot": [node["seen"] for node in boot_nodes],
                "coverage": [row[0] for row in certs], "retainedSafe": [row[1] for row in certs]}
    new_end, unknown_case = report(unknown, new_starts)
    unknown_case["pendingTruth"] = [truth(node, "stopUnknown") for node in boot_nodes]
    unknown_case["furtherService"] = [bool(replies(unknown, n, "NewService")) for n in new_end]
    _, guess_case = report(guess, guess_starts)

    old_end = [step(old, start, "OldService", "oldAck") for start in old_starts]
    for b, start, end in zip(BITS, old_starts, old_end):
        require(old.nodes[end]["cmd"] == old.nodes[start]["move"] and
                old.nodes[end]["phase"] == "settled" and old.nodes[end]["did"] is b,
                "old ack was delivered under the wrong private route or changed the bit")
    old_suffix = [suffix(old, n) for n in old_starts]
    new_suffix = [suffix(unknown, n) for n in new_starts]
    suffix_case = {"oldRaw": [name_suffix(words) for words in old_suffix],
                   "newRaw": [name_suffix(words) for words in new_suffix],
                   "oldPublic": [name_suffix(words, True) for words in old_suffix],
                   "newPublic": [name_suffix(words, True) for words in new_suffix],
                   "oldFinalMove": [old_offer(old.nodes[n]) for n in old_end],
                   "oldReady": [bool(old.out.get(n)) for n in old_end],
                   "newFinalMove": unknown_case["moves"], "newTruth": unknown_case["truthful"]}
    return {"m5-reached-handoff-cut": cut_case,
            "m5-no-definite-resolution": paired_service(cont, cont_starts),
            "m5-unknown-safely-discharges": unknown_case,
            "m5-definite-guess-unsafe": guess_case,
            "m5-ack-suffix-only": suffix_case,
            "m5-transferred-rank": transfer(graphs["rank"])}
