"""Produce untrusted hints for backward propagation of successful returns.

The kernel verifies every chosen precondition at the corresponding raw
block, its successors, and each monitored call's continuation.
"""
from . import dispatch, ullbc
from .project import local, normal, reachable, require


def mark(f, gates, j, condition):
    require(gates.setdefault(j, condition) == condition, f.key, j, "conflicting return obligations")


def terminator(f, j):
    return f.blocks[j]["terminator"]["kind"]


def stores_result(f, j):
    return any("Assign" in s["kind"] and local(s["kind"]["Assign"][0]) == 0
               for s in f.blocks[j]["statements"])


def tails(f, gates, roots):
    """Propagate an installed return value through cleanup and joins."""
    seen = set()
    todo = set(roots)
    while todo:
        j = todo.pop()
        if j in seen:
            continue
        seen.add(j)
        mark(f, gates, j, ".ok 0")
        todo.update(normal(terminator(f, j)))


def rejects(f, gates, roots):
    """Find error constructors after a failed Boolean check."""
    seen, done = set(), set()
    todo = set(roots)
    while todo:
        j = todo.pop()
        if j in seen:
            continue
        seen.add(j)
        mark(f, gates, j, ".never")
        (done if stores_result(f, j) else todo).update(normal(terminator(f, j)))
    return done


def through_jumps(f, gates, j, slot):
    seen = set()
    while j not in seen:
        seen.add(j)
        mark(f, gates, j, f".ok {ullbc.nat(slot)}")
        t = terminator(f, j)
        if "Goto" not in t:
            return
        j = t["Goto"]["target"]


def obligations(c, f, sites):
    gates, clean, bad = {}, set(), set()
    for b in reachable(f):
        term = terminator(f, b)
        if b in sites and sites[b][2] in ("mir::version", "mir::dimension"):
            bad.add(term["Switch"]["targets"]["If"][0])
        if "Call" not in term:
            continue
        edge = term["Call"]
        inv, j = edge["call"], edge["target"]
        path = c.callee(inv)
        dst = local(inv["dest"])
        if path == dispatch.RESULT + "branch":
            mark(f, gates, j, f".flow {ullbc.nat(dst)}")
        elif path == dispatch.RESULT + "from_residual":
            mark(f, gates, b, ".never")
            clean.add(j)
        elif path in (dispatch.RESULT + "map", dispatch.RESULT + "map_err"):
            through_jumps(f, gates, j, dst)
            if dst == 0:
                clean.add(j)
        elif b in sites and sites[b][0] in ("call", "predicate"):
            if c.ty_name(inv["dest"]["ty"]) == "core::result::Result":
                if dst == 0:
                    clean.add(j)
                else:
                    through_jumps(f, gates, j, dst)
            else:
                expect = sites[b][0] == "predicate"
                mark(f, gates, j, f".flag {ullbc.nat(dst)} {ullbc.flag(expect)}")
                branches = terminator(f, j)["Switch"]["targets"]["If"]
                bad.add(branches[int(expect)])
    tails(f, gates, clean | rejects(f, gates, bad))
    return gates


def generate(c, modules):
    lines = [
        "inductive ReturnNeed",
        "  | any",
        "  | ok (slot : Nat)",
        "  | flow (slot : Nat)",
        "  | flag (slot : Nat) (value : Bool)",
        "  | never",
        "  deriving DecidableEq",
        "",
        "def returnNeeds : Nat → List (Nat × ReturnNeed)",
    ]
    parts = [p for group in modules.values() for p in group]
    for i, (f, _, _, sites, *_) in enumerate(parts):
        gates = obligations(c, f, sites)
        if gates:
            pairs = [f"({ullbc.nat(j)},{g})" for j, g in sorted(gates.items())]
            lines.append(f"  | {i} => [" + ",".join(pairs) + "]")
    lines.append("  | _ => []")
    return ullbc.module([], lines)
