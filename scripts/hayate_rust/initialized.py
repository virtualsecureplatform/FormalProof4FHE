"""Forward analysis for definitely initialized local origins.

Each register is one bit. A meet takes intersection, including at loop
headers. Bit zero on a checked Result is conditional on a successful tag.
The Lean checker checks the initial state, each read, local update and
normal successor, with no assumption about the iteration count.
"""
from collections import deque

from .assignments import sources
from .mir import statement
from .project import normal, reachable, root, variable


def effects(q, moves, checked, i):
    index = 0
    for st in q.f.blocks[i]["statements"]:
        emitted = statement(q.c, st, None)
        if emitted is None:
            continue
        kind = st["kind"]
        d = root(kind["Assign"][0]) if "Assign" in kind else kind["StorageLive"]
        yield d, moves.get((i, index)), checked and emitted == ".result 0 1"
        index += 1
    term = q.end(i)
    if "Call" not in term:
        return
    call = term["Call"]["call"]
    name = q.c.callee(call)
    if i in q.sel:
        index += int(q.sel[i][0] == "visit")
    elif name in {"core::result::impl::expect", "core::result::impl::unwrap"}:
        index += int(variable(call["args"][0]) is not None)
    d = root(call["dest"])
    yield d, moves.get((i, index)), checked and d == 0 and name == "core::result::impl::from_residual"


def entries(q, writes, checked):
    inputs, moves, _, _ = writes
    changes = {i: list(effects(q, moves, checked, i)) for i in reachable(q.f)}
    pending = deque([0])
    states = {0: set(inputs)}
    while pending:
        i = pending.popleft()
        assigned = states[i].copy()
        for d, move, err in changes[i]:
            if err or (move and all(s != 0 and s in assigned for s in sources(move[1]))):
                assigned.add(d)
            else:
                assigned.discard(d)
        for t in normal(q.end(i)):
            if t not in states or not states[t] <= assigned:
                states[t] = assigned & states.get(t, assigned)
                pending.append(t)
    return {i+1: sum(1 << d for d in row) for i, row in states.items()}


def section(f, record):
    lines = ["namespace " + f.key, "def initialized : Nat → Nat"]
    for pc, bits in sorted(record.items()):
        if bits:
            lines.append(f"  | {pc} => {hex(bits)}")
    lines.extend([
        "  | _ => 0", "",
        "theorem assigned_before_use :",
        "    HayateRustInitialization.valid registers partition blocks initialized = true :=",
        "  by decide +kernel", "",
        "end " + f.key, "",
    ])
    return "\n".join(lines)

NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, sections):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustInitialization",
        "", "@[expose] public section",
        "-- Generated from register assignments by scripts/check-hayate-source.py.",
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
        files["Initialized" + label] = module(["Writes" + label],
            [section(f, modules.entries[f.key]) for f, *_ in group])
    lines = ["def initialized : Nat → HayateRustInitialization.Entries"]
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => {f.key}.initialized")
    lines.extend([
        "  | _ => v16.initialized", "",
        "theorem initialized_registers (i : Nat) :",
        "    HayateRustInitialization.valid (registers i) (partition i) (methods i) (initialized i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.assigned_before_use")
    lines.append(f"  | _+{len(parts)} => exact v16.assigned_before_use")
    files["Initialized"] = module(["Writes", *files], lines)
    return files
