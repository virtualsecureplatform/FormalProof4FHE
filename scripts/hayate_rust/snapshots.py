"""Candidate sets of call results already produced, including on failure.

All normal successors are considered. The Lean checker separately verifies
that no projected result can be overwritten, that callbacks are unbound,
and that every assignment referring to a call result is at its destination.
"""
from collections import deque

from .project import normal, reachable


def history(item):
    f, _, _, selected, _, args, _ = item
    succ = {i: normal(f.blocks[i]["terminator"]["kind"]) for i in reachable(f)}
    pending = deque(succ)
    states = {i: 0 for i in succ}
    while pending:
        i = pending.popleft()
        bits = states[i]
        if i in selected and args[i][1] is not None:
            bits |= 1 << selected[i][1]
        for t in succ[i]:
            if bits & ~states[t]:
                states[t] |= bits
                pending.append(t)
    return {i+1: bits for i, bits in states.items()}


def section(item):
    f = item[0]
    lines = ["namespace " + f.key, "def seen : Nat → Nat"]
    for pc, bits in sorted(history(item).items()):
        if bits:
            lines.append(f"  | {pc} => {hex(bits)}")
    lines.extend([
        "  | _ => 0", "",
        "theorem fresh :",
        "    HayateRustSnapshots.valid registers blocks seen = true :=",
        "  by decide +kernel", "",
        "end " + f.key, "",
    ])
    return "\n".join(lines)

NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, sections):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustSnapshots",
        "", "@[expose] public section",
        "-- Generated from normal control flow by scripts/check-hayate-source.py.",
        "namespace " + NS,
        "",
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 65000000", "",
        *sections, "", "end " + NS, "",
    ])


def generate(modules, parts):
    files = {}
    for name, group in modules.items():
        label = name.capitalize()
        files["Snapshots" + label] = module(["Writes" + label],
            [section(item) for item in group])
    lines = ["def seen : Nat → HayateRustSnapshots.Entries"]
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => {f.key}.seen")
    lines.extend([
        "  | _ => v16.seen", "",
        "theorem snapshots_valid (i : Nat) :",
        "    HayateRustSnapshots.valid (registers i) (methods i) (seen i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.fresh")
    lines.append(f"  | _+{len(parts)} => exact v16.fresh")
    files["Snapshots"] = module(["Writes", *files], lines)
    return files
