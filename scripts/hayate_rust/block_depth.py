"""Rank normal edges which need not advance the instruction counter.

An empty block can still have storage deaths, mentions, a drop or a
branch. The kernel checks all ranks against the instruction lists and
all normal successors, independently of the classification used here.
"""

from . import mir
from .project import normal, reachable, require


def ranks(f, sites):
    empty = {}
    for j in reachable(f):
        block = f.blocks[j]
        if any(not ({"StorageDead", "PlaceMention"} & st["kind"].keys())
               for st in block["statements"]):
            continue
        end = block["terminator"]["kind"]
        if "Call" in end or (end == "Return" and j in sites):
            continue
        empty[j] = normal(end)
    heights = {}
    active = set()

    def rank(j):
        if j not in empty:
            return 0
        if j not in heights:
            require(j not in active, f.key, "empty block cycle", j)
            active.add(j)
            heights[j] = 1 + max(map(rank, empty[j]), default=0)
            active.remove(j)
        return heights[j]

    for j in empty:
        rank(j)
    return heights


def generate(parts):
    lines = [
        "module", "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace " + mir.NS + ".BlockDepth", "",
        "set_option maxRecDepth 30000", "set_option maxHeartbeats 20000000", "",
    ]
    cases = []
    for i, (f, _, _, sites, *_) in enumerate(parts):
        heights = ranks(f, sites)
        if not heights:
            continue
        lines.append(f"def {f.key} : Nat → Nat")
        lines.extend(f"  | {j} => {h}" for j, h in sorted(heights.items()))
        lines.extend(["  | _ => 0", ""])
        cases.append(f"  | {i} => {f.key}")
    lines.extend([
        "def depth : Nat → Nat → Nat", *cases,
        "  | _ => fun _ => 0", "", "end " + mir.NS + ".BlockDepth", "",
    ])
    return "\n".join(lines)
