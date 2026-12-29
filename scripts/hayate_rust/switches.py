"""Project the actual instructions which produce Rust switch values.

A tag is an integer discriminant, a Boolean result, or the comparison
of an integer, length or Option tag with a constant. Lean checks that
the observed relation persists up to the branch and implies the tests
on the selected Rust successor. A backward analysis of the return
place discharges failed PartialEq::ne edges without assuming a value.
"""
from collections import defaultdict, deque

from .mir import statement
from .views import labels
from .project import local, normal, reachable, require, root, variable
from .values import render


def status(q, checked):
    # 0 is unreachable on a normal return, 1 requires a zero return
    # tag, 2 is unconstrained. Block numbers start at zero in Rust.
    states = {i: 0 for i in reachable(q.f)}
    predecessors = defaultdict(set)
    for i in states:
        for j in normal(q.end(i)):
            predecessors[j].add(i)
    todo = deque(states)
    while todo:
        i = todo.popleft()
        term = q.end(i)
        if term == "Return":
            need = 1 if checked else 2
        else:
            need = max((states[j] for j in normal(term)), default=0)
        if need == 1:
            if "Call" in term and root(term["Call"]["call"]["dest"]) == 0:
                name = q.c.callee(term["Call"]["call"])
                need = 0 if name == "core::result::impl::from_residual" else 2
            else:
                for st in reversed(q.f.blocks[i]["statements"]):
                    expr = statement(q.c, st, None)
                    if expr and expr.split()[1] == "0":
                        need = 0 if expr == ".result 0 1" else 2
                        break
        if states[i] != need:
            require(states[i] < need, q.f.key, i, states[i], need)
            states[i] = need
            todo.extend(predecessors[i])
    return {i+1: (".dead" if v == 0 else ".zero") for i, v in states.items() if v < 2}


def compare(value, target):
    return f".compare ({render(value)}) {target}"


def producer(q, block, slot, integer):
    (pc, kind, expr), = q.writes[slot]
    steps = q.f.blocks[pc]["statements"]
    index = 0
    if kind == "call":
        index = sum(statement(q.c, st, None) is not None for st in steps)
        name = q.c.callee(expr)
        require(not integer, q.f.key, block, name)
        if name in {"core::slice::impl::is_empty", "alloc::vec::impl::is_empty"}:
            source = compare(("length", q.operand(expr["args"][0])), 0)
        elif name in {"core::option::impl::is_some", "core::option::impl::is_none"}:
            source = compare(q.operand(expr["args"][0]), int(name.endswith("is_some")))
        else:
            action, _, _, _ = q.sel[pc]
            index += int(action == "visit")
            if action == "call":
                require(name.endswith("::ne"), q.f.key, block, name)
                source = ".negative"
            else:
                source = ".boolean"
    else:
        require(kind == "assign", q.f.key, block, slot)
        for st in steps:
            code = st["kind"]
            if "Assign" in code and local(code["Assign"][0]) == slot:
                break
            index += int(statement(q.c, st, None) is not None)
        else:
            raise ValueError((q.f.key, block, slot, "missing switch definition"))
        if integer:
            require("Discriminant" in expr, q.f.key, block, slot)
            source = ".tag"
        elif "BinaryOp" in expr and expr["BinaryOp"][0] == "Eq":
            _, left, right = expr["BinaryOp"]
            tag, n = q.operand(right)
            require(tag == "size", q.f.key, block, slot)
            source = compare(q.operand(left), n)
        elif "Use" in expr and (d := variable(expr["Use"][0])) is not None and (
                len(q.writes[d]) == 1 and q.writes[d][0][1] == "call" and
                q.c.callee(q.writes[d][0][2]) == "core::option::impl::is_some"):
            source = ".copyPresence"
        else:
            source = ".boolean"
    return pc, index, source


def program(q, sinks, checked):
    relevant = {src for src, *_ in q.guards}
    starts, writes, need, observed = {}, {}, {}, {}
    for i, edges in sinks.items():
        if "Switch" not in q.end(i) or edges[0][0] not in relevant:
            continue
        switch = q.end(i)["Switch"]
        slot = variable(switch["discr"])
        integer = "SwitchInt" in switch["targets"]
        require(integer or q.c.resolve(q.f.locals[slot]["ty"]) == {"Literal": "Bool"},
                q.f.key, i, slot)
        pc, idx, src = producer(q, i, slot, integer)
        require((pc, idx) not in writes or writes[pc, idx] == src, q.f.key, i, pc)
        writes[pc, idx] = src
        observed[slot] = src
        if pc != i:
            starts[i+1] = f"observation {slot} ({src})"
        if src == ".negative" and not need:
            need = status(q, checked)
    return writes, starts, need, labels(q, observed)

def section(f, tables):
    writes, facts, need, _ = tables
    lines = ["namespace " + f.key, "def producers : MethodCode := ⟨fun"]
    for (b, i), value in sorted(writes.items()):
        lines.append(f"  | {b}, {i} => some ({value})")
    lines.extend(["  | _, _ => none⟩", "", "def branches : Certificate := ⟨(fun"])
    for pc, fact in sorted(facts.items()):
        lines.append(f"  | {pc} => some ({fact})")
    lines.append("  | _ => none), (fun")
    for pc, tag in sorted(need.items()):
        lines.append(f"  | {pc} => {tag}")
    lines.extend([
        "  | _ => .free)⟩", "",
        "theorem conditional :",
        "    HayateRustSwitches.valid registers blocks producers branches = true :=",
        "  by decide +kernel", "",
        "end " + f.key, "",
    ])
    return "\n".join(lines)

NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, sections):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustSwitches",
        "", "@[expose] public section",
        "-- Generated from normal control flow by scripts/check-hayate-source.py.",
        "namespace " + NS, "open HayateRustSwitches",
        "",
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 65000000", "",
        *sections, "", "end " + NS, "",
    ])


def generate(modules, parts):
    files = {}
    for name, group in modules.items():
        label = name.capitalize()
        files["Switches" + label] = module(["Writes" + label],
            [section(f, modules.switches[f.key]) for f, *_ in group])
    lines = []
    for name, ty in [("producers", "MethodCode"), ("branches", "Certificate")]:
        lines.append(f"def {name} : Nat → {ty}")
        for i, (f, *_) in enumerate(parts):
            lines.append(f"  | {i} => {f.key}.{name}")
        lines.append(f"  | _ => v16.{name}\n")
    lines.extend([
        "theorem branches_valid (i : Nat) :",
        "    HayateRustSwitches.valid (registers i) (methods i) (producers i) (branches i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.conditional")
    lines.append(f"  | _+{len(parts)} => exact v16.conditional")
    files["Switches"] = module(["Writes", *files], lines)
    return files
