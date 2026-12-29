"""Generate an untrusted upper bound on remaining transcript forks.

A certificate contains a three-bit potential per MIR block. Lean checks
the local inequalities at every successor, the entries of all callees
and zero cost for every repeatable parallel worker.
"""
from .project import normal, reachable, require

FORK = "helper::transcript::impl::fork_classical_extension"


def remaining(parts, index):
    graph = {}
    for method, (f, _, _, selected, *_) in enumerate(parts):
        for i in reachable(f):
            callee = selected[i][2] if i in selected else None
            children = [(method, j) for j in normal(f.blocks[i]["terminator"]["kind"])]
            graph[method, i] = callee, children
    cost = dict.fromkeys(graph, 0)
    while True:
        changed = False
        for edge, (callee, children) in reversed(graph.items()):
            value = cost[index[callee][0], 0] if callee in index else int(callee == FORK)
            value += max((cost[k] for k in children), default=0)
            if value > cost[edge]:
                require(value <= 4, "too many children", edge, value)
                cost[edge] = value
                changed = True
        if not changed:
            return cost


def generate(parts, index):
    cost = remaining(parts, index)
    packed = [0] * len(parts)
    for (i, bb), value in cost.items():
        packed[i] |= value << (3*(bb + 1))
    ns = "FormalProof4FHE.HasteBoots.HayateRustSource"
    lines = ["module", "", "@[expose] public section",
             "-- Fork counts checked against every normal edge by HayateRustForks.",
             "namespace " + ns, "", "def capacities : Nat → Nat"]
    for i, value in enumerate(packed):
        lines.append(f"  | {i} => 0x{value:x}")
    lines.extend([f"  | _ => 0x{packed[0]:x}", "", "end " + ns, ""])
    return "\n".join(lines)
