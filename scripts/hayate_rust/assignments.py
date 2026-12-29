"""Observed ULLBC writes at their actual instruction offsets.

Retain every definition of a referenced local, including repeated and
branch-dependent assignments. Unobserved writes clear the destination.
The Lean checker compares their direct register reads to the candidate
equations and checks all successor edges in each feasible branch.
"""
from collections import defaultdict

from .mir import statement
from .project import local, normal, reachable, require, variable
from .values import render


def instructions(q, i, observed):
    block = q.f.blocks[i]
    index = 0
    # The statement classifier and the data projection consume the same
    # position for a local comparison, even when it is monitored as a call.
    for st in block["statements"]:
        if statement(q.c, st, None) is None:
            continue
        if "Assign" in st["kind"]:
            lhs, rhs = st["kind"]["Assign"]
            d = local(lhs)
            if d in observed:
                value = q.assigned(rhs)
                if value != ("error",):
                    yield index, d, value
        index += 1
    term = q.end(i)
    if "Call" not in term:
        return
    call = term["Call"]["call"]
    d = local(call["dest"])
    if d not in observed:
        return
    if i in q.sel and q.sel[i][0] == "visit":
        index += 1
    elif i not in q.sel and q.c.callee(call) in (
        "core::result::impl::expect", "core::result::impl::unwrap"
    ):
        # These split into a guard followed by their destination write.
        index += int(variable(call["args"][0]) is not None)
    value = q.called(i, call)
    if value != ("error",):
        yield index, d, value


def mask(indices):
    return hex(sum(1 << (i + 1) for i in set(indices)))


def partition(q):
    key = q.f.key
    mode = {
        "batchPair": "count", "batchSingle": "count",
        "algebra": "lookup", "stackedAlgebra": "lookup", "beep": "beep",
    }.get(key, "plain")
    if mode == "plain":
        return "⟨.plain,0,0,0⟩"
    early = set()
    if mode == "count":
        pivot = ("ret", 4)
        back = defaultdict(set)
        for i in reachable(q.f):
            for j in normal(q.end(i)):
                back[j].add(i)
        todo = [i for i, (_, label, _, _) in q.sel.items() if label == 4]
        while todo:
            i = todo.pop()
            if i not in early:
                early.add(i)
                todo.extend(back[i])
    else:
        pivot = ("arg", 6) if mode == "lookup" else ("zero",)
    def blocks(choice):
        return mask(q.arms(pivot, choice=choice) | {-1})
    return f"⟨.{mode},{mask(early)},{blocks(True)},{blocks(False)}⟩"


def sources(t):
    if t[0] == "reg":
        yield t[1]
    elif t[0] != "bytes":
        for child in t[1:]:
            if isinstance(child, tuple):
                yield from sources(child)


def data(q, definitions):
    inputs = [i for i in range(1, q.f.arity+1) if i in definitions]
    moves = {}
    for i in sorted(reachable(q.f)):
        for offset, d, value in instructions(q, i, definitions):
            require((i, offset) not in moves, q.f.key, i, offset)
            # A read outside the observed slice has no origin. As with
            # any unobserved assignment this clears the destination.
            # The positive BEEP return uses such a local. Its result is
            # never requested by the zero-round return observation.
            if all(src in definitions for src in sources(value)):
                moves[i, offset] = d, value
    return inputs, moves, partition(q), origins(definitions)


def origins(defs):
    """Propose the origin stored at each observed assignment.

    The kernel checks this table against the actual writes and readers.
    A wrong table, including one that drops a required read, cannot
    establish the per-assignment invariant.
    """
    values = {}

    def project(i, v):
        if v and v[0] in ("pair", "prepend"):
            if i == 0:
                return v[1]
            if v[0] == "prepend":
                return project(i-1, v[2])
            if i == 1:
                return v[2]
        return ("field", i, v)

    def read(t):
        kind, *args = t
        if kind == "reg":
            d, = args
            if d not in values:
                values[d] = read(defs[d])
            return values[d]
        if kind == "opaque":
            return None
        if kind in {"arg", "ret", "size", "flag", "bytes", "named", "empty", "absent"}:
            return t
        if kind == "field":
            return project(args[0], read(args[1]))
        if kind == "less":
            return ("ge", ("size", args[1]-1), read(args[0]))
        x, *rest = map(read, args)
        if kind in {"shared", "deref", "payload", "discriminant", "widen", "slice", "range",
                    "ok", "mapErr", "inspect", "branch", "orElse"}:
            return x
        if kind == "lifted":
            return ("field", 7, x)
        if kind == "liftFlag":
            return x[1] if x and x[0] == "present" else None
        if kind == "liftPayload":
            return ("field", 2, ("field", 0, x))
        if kind == "roundCount":
            return ("length", ("field", 2, x))
        if kind == "positive":
            return ("unequal", x, ("size", 0))
        if kind == "index":
            y, = rest
            if y and y[0] == "size":
                return ("field", y[1], x)
            return ("idx", x, y)
        if kind == "common":
            return x if x == rest[0] else None
        return ({"checkedLog": "logTwo", "checkedAdd": "add"}.get(kind, kind), x, *rest)

    for d in sorted(defs):
        read(("reg", d))
    return values


def section(f, data):
    from .generate import expr
    inputs, moves, split, candidates = data
    grouped = defaultdict(list)
    for (i, offset), (d, value) in moves.items():
        grouped[i].append((offset, d, value))
    lines = [
        "namespace " + f.key,
        "def writes : Nat → Nat → Option Term",
    ]
    for i, items in grouped.items():
        lines.append(f"  | {i} => fun")
        for offset, d, value in items:
            lines.append(f"    | {offset} => some ({render(value)}) -- _{d}")
        lines.append("    | _ => none")
    lines.extend([
        "  | _ => fun _ => none", "",
        "def registers : HayateRustAssignments.Program :=",
        f"  ⟨{inputs},writes,arguments,observations⟩",
        "def proposed : File",
        *(f"  | {i} => {expr(value)}" for i, value in sorted(candidates.items())),
        "  | _ => .hole",
        "def partition : HayateRustProvenance.Partition :=",
        "  " + split.replace("⟨", "⟨proposed,"), "",
        "theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=",
        "  by decide +kernel", "",
        "end " + f.key, "",
    ])
    return "\n".join(lines)

NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, sections):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustProvenance",
        "", "@[expose] public section",
        "-- Generated from local writes by scripts/check-hayate-source.py.",
        "namespace " + NS,
        "open HayateRustLocals", "",
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 65000000", "",
        *sections, "", "end " + NS, "",
    ])


def generate(modules, parts):
    files = {}
    for name, group in modules.items():
        label = name.capitalize()
        files["Writes" + label] = module(["Locals" + label],
            [section(f, modules.writes[f.key]) for f, *_ in group])
    lines = []
    for name, typ in [("registers", "HayateRustAssignments.Program"),
                      ("partition", "HayateRustProvenance.Partition")]:
        lines.append(f"def {name} : Nat → {typ}")
        for i, (f, *_) in enumerate(parts):
            lines.append(f"  | {i} => {f.key}.{name}")
        lines.append(f"  | _ => v16.{name}\n")
    lines.extend([
        "theorem assignments_checked (i : Nat) :",
        "    HayateRustProvenance.valid (registers i) (equations i) (methods i) (partition i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.checked_writes")
    lines.append(f"  | _+{len(parts)} => exact v16.checked_writes")
    files["Writes"] = module(["Locals", *files], lines)
    return files
