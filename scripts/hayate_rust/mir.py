"""Render normal ULLBC basic blocks separately from the boolean graph.

The Lean simulation does not rely on graph(), classify_call(), the chosen
register mask or fresh-node allocation being correct. It checks the control
projection against these blocks, including silent writes and callbacks.
"""
from collections import defaultdict

from .project import local, path, reachable, require, root, variable


class Modules(dict):
    def __init__(self):
        super().__init__()
        self.blocks = {}
        self.equations = {}
        self.writes = {}
        self.entries = {}
        self.switches = {}


def site_forms(sel, args):
    variants = defaultdict(list)
    refs = {}
    for key, (_, label, _, _) in sel.items():
        operands = args[key][0]
        seen = variants[label]
        if operands not in seen:
            seen.append(operands)
        point = 2 * key if key >= 0 else -2 * key - 1
        refs[key] = f"⟨{label},{seen.index(operands)},{point}⟩"
    return refs


def statement(c, obj, test):
    st = obj["kind"]
    if "StorageLive" in st:
        return ".live " + str(st["StorageLive"])
    if "Assign" not in st:
        # Dead locals cannot be read until StorageLive. Mentions and
        # storage death have no value or successful-call observation.
        require(test is None and ("StorageDead" in st or "PlaceMention" in st or st == "Nop"), st)
        return None
    lhs, value = st["Assign"]
    d = local(lhs)
    if test is not None:
        ref, slot = test
        require(slot == d and value["BinaryOp"][0] == "Ne", st)
        return f".ne {d} {ref}"
    if d is None:
        return f".other {root(lhs)}"
    if "Use" in value:
        src = variable(value["Use"][0])
        if src is not None:
            return f".use {d} {src}"
    if "Discriminant" in value:
        src = local(value["Discriminant"])
        if src is not None:
            return f".discriminant {d} {src}"
    if "Aggregate" in value and "Adt" in value["Aggregate"][0]:
        typ, variant, _ = value["Aggregate"][0]["Adt"]
        if "Adt" in typ["id"] and path(c.types[typ["id"]["Adt"]]) == "core::result::Result":
            require(variant in (0, 1), value)
            return f".result {d} {variant}"
    return f".other {d}"


def callee(c, f, call, i, sel, refs):
    name = c.callee(call)
    d = local(call["dest"])
    if d is None:
        require(i not in sel, f.key, i)
        return ".other"
    if i in sel:
        action = sel[i][0]
        if action == "visit":
            return f"(.visit {refs[i]})"
        ty = c.ty_name(f.locals[d]["ty"])
        if -i-1 in refs:
            require(ty == "core::result::Result" and action == "call", f.key, i)
            return f"(.parallel {refs[i]} {refs[-i-1]})"
        if ty == "core::result::Result":
            require(action == "call", f.key, i)
            return f"(.result {refs[i]})"
        require(c.resolve(f.locals[d]["ty"]) == {"Literal": "Bool"}, ty)
        op = {"call": "expectFalse", "predicate": "expectTrue"}[action]
        return f"(.{op} {refs[i]})"

    if name == "core::result::impl::from_residual":
        return ".residual"
    if name in {"core::result::impl::expect", "core::result::impl::unwrap",
                "core::result::impl::branch", "core::result::impl::map",
                "core::result::impl::map_err", "core::result::impl::inspect"}:
        src = variable(call["args"][0])
        if src is not None:
            require(c.ty_name(f.locals[src]["ty"]) == "core::result::Result", f.key, i, src)
            op = {"expect": "unwrap", "unwrap": "unwrap", "branch": "branch"}.get(
                name.split("::")[-1], "map")
            return f"(.{op} {src})"
    return ".other"


def terminator(c, f, i, term, sel, refs):
    if term == "Return":
        if i in sel:
            require(sel[i][2] == "mir::return", f.key, i)
            return f".ret (some {refs[i]})"
        return ".ret none"
    if "Call" in term:
        call = term["Call"]["call"]
        fn = callee(c, f, call, i, sel, refs)
        return f'.invoke {root(call["dest"])} {fn} {term["Call"]["target"]}'
    if "Switch" in term:
        switch = term["Switch"]
        discr = variable(switch["discr"])
        require(discr is not None, f.key, i)
        arms = switch["targets"]
        if "If" in arms:
            yes, no = arms["If"]
            hook = "none"
            if i in sel and sel[i][2] == "mir::empty_trailer":
                st = f.blocks[i]["statements"][-1]["kind"]["Assign"]
                require(local(st[0]) == discr and st[1]["BinaryOp"][0] == "Gt", i, st)
                require(st[1]["BinaryOp"][2]["Const"]["kind"]["Literal"]["Scalar"] ==
                        {"Unsigned": ["Usize", "0"]}, i, st)
                hook = f"(some {refs[i]})"
            return f".bool {discr} {yes} {no} {hook}"
        _, cases, other = arms["SwitchInt"]
        values = [(int(next(iter(x["Scalar"].values()))[1]), bb) for x, bb in cases]
        require(all(tag >= 0 for tag, _ in values), f.key, i)
        return f".switchInt {discr} {values} {other}"
    require(i not in sel, f.key, i)
    if "Abort" in term or term == "UnwindResume":
        return ".abort"
    key = next(iter(term))
    op = {"Goto": "jump", "Drop": "drop", "Assert": "assertOk"}[key]
    return f'.{op} {term[key]["target"]}'


def comparison_types(c, f, sel):
    """Pin equality operators to the corresponding kernel monomorphizations."""
    for i, (kind, _, name, _) in sel.items():
        if name in {"mir::version", "mir::dimension", "mir::empty_trailer"}:
            instr = f.blocks[i]["statements"][-1]["kind"]["Assign"]
            op, x, y = instr[1]["BinaryOp"]
            target = "U32" if name == "mir::version" else "Usize"
            require(c.resolve(instr[0]["ty"]) == {"Literal": "Bool"}, f.key, i)
            for operand in (x, y):
                (body,) = operand.values()
                require(c.resolve(body["ty"]) == {"Literal": {"UInt": target}}, f.key, i)
            if name == "mir::empty_trailer":
                require(kind == "visit" and op == "Gt" and
                        y["Const"]["kind"]["Literal"]["Scalar"]["Unsigned"] == ["Usize", "0"],
                        f.key, i)
            else:
                require(kind == "call" and op == "Ne", f.key, i)
        elif name in {"core::cmp::PartialEq::ne", "core::cmp::impls::impl::ne"}:
            call = f.blocks[i]["terminator"]["kind"]["Call"]["call"]
            decl = c.functions[call["func"]["Regular"]["kind"]["Fun"]["Regular"]]
            require(kind == "call" and path(decl) == name, f.key, i)
            sig = decl["signature"]
            require(len(sig["inputs"]) == 2 and c.resolve(sig["output"]) == {"Literal": "Bool"},
                    f.key, i)
            digest = name == "core::cmp::PartialEq::ne"
            for raw in sig["inputs"]:
                ty = c.resolve(raw)
                for _ in range(1 if digest else 2):
                    require(ty["Ref"][2] == "Shared", f.key, i)
                    ty = c.resolve(ty["Ref"][1])
                idx = ty["Adt"]["id"]
                if digest:
                    require(path(c.types[idx["Adt"]]) == "pcs::utils::hash::Digest512", f.key, i)
                else:
                    require(idx == {"Builtin": "Str"}, f.key, i)


def rows(c, f, sel, args, sinks, hints, checked):
    comparison_types(c, f, sel)
    refs = site_forms(sel, args)
    data = []
    for i in reachable(f):
        b = f.blocks[i]
        statements = b["statements"]
        t = b["terminator"]["kind"]
        special = None
        if i in sel and sel[i][2] in {"mir::version", "mir::dimension"}:
            special = (refs[i], variable(t["Switch"]["discr"]))
        writes = []
        for j, st in enumerate(statements):
            value = statement(c, st, special if j+1 == len(statements) else None)
            if value:
                writes.append(value)
        end = terminator(c, f, i, t, sel, refs)
        probe = sinks[i][0][0] if "Switch" in t else 0
        start = hints[i]
        data.append(f"⟨{i},{start},{probe},[{','.join(writes)}],{end}⟩")
    mask = sum(1 << i for i in hints["tracked"])
    return str(checked).lower(), mask, data


def section(f, components):
    checked, mask, blocks = components
    return "\n".join([
        "namespace " + f.key,
        "def blocks : HayateRustMir.Method :=",
        f"  ⟨{checked},0x{mask:x},",
        "   [" + ",\n    ".join(blocks) + "],",
        "    guards,sites⟩", "",
        "theorem compiled : HayateRustMir.Compiles blocks method :=",
        "  ⟨by decide +kernel,rfl,rfl,by decide +kernel⟩",
        "end " + f.key, "",
    ])


NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, contents):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustMir",
        "", "@[expose] public section",
        "-- Generated from the normal ULLBC blocks by scripts/check-hayate-source.py.",
        "namespace " + NS, "",
        "set_option maxRecDepth 52000",
        "set_option maxHeartbeats 18000000", "",
        *contents, "", "end " + NS, "",
    ])


def generate(modules, parts):
    files = {}
    for name, group in modules.items():
        label = name.capitalize()
        files["Blocks" + label] = module([label],
            [section(f, modules.blocks[f.key]) for f, *_ in group])
    lines = ["def methods : Nat → HayateRustMir.Method"]
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => {f.key}.blocks")
    lines.extend([
        "  | _ => v16.blocks", "",
        "theorem compiled_methods (i : Nat) :",
        "    HayateRustMir.Compiles (methods i) (library i) := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.compiled")
    lines.append(f"  | _+{len(parts)} => exact v16.compiled")
    files["Blocks"] = module(["Library", *files], lines)
    return files
