"""Normal edges and result discriminants of the pinned Charon ULLBC.

This projection deliberately forgets untracked computations. A call to
an unknown function can have either result. Only standard Result plumbing
and direct discriminant tests constrain a tag. Rust unwinding exits the
current frame and contributes no normal return from that frame.
"""
from collections import defaultdict
from dataclasses import dataclass
import json


def require(condition, *why):
    if not condition:
        raise ValueError(why)


def path(item):
    pieces = []
    for part in item["item_meta"]["name"]:
        if "Ident" in part:
            name, disambiguator = part["Ident"]
            pieces.append(name if not disambiguator else f"{name}#{disambiguator}")
        elif "Instantiated" in part:
            # Function and type instances are resolved by definition ID
            # before selecting a target in concrete.py.
            continue
        elif "Impl" in part:
            pieces.append("impl")
        else:
            raise ValueError(part)
    return "::".join(pieces)


def local(place):
    return place["kind"].get("Local")


def root(place):
    while "Projection" in place["kind"]:
        place = place["kind"]["Projection"][0]
    return place["kind"]["Local"]


def variable(op):
    if "Move" in op:
        return local(op["Move"])
    if "Copy" in op:
        return local(op["Copy"])
    return None


def find_cons(obj, table):
    if isinstance(obj, dict):
        if "HashConsedValue" in obj:
            key, value = obj["HashConsedValue"]
            require(key not in table, key)
            table[key] = value
            find_cons(value, table)
        else:
            for value in obj.values():
                find_cons(value, table)
    elif isinstance(obj, list):
        for value in obj:
            find_cons(value, table)


def rebase_types(crate, first):
    """Apply one translation to every interned type definition and reference."""
    require(crate.ids and type(first) is int and first >= 0, "invalid type table")
    shift = first - min(crate.ids)

    relabel_types(crate, {i: i + shift for i in crate.ids})


def relabel_types(crate, numbering):
    """Relabel only interned types and require a bijection on their domain."""
    require(crate.ids.keys() == numbering.keys() and
            len(set(numbering.values())) == len(crate.ids) and
            all(type(n) is int and n >= 0 for n in numbering.values()), "invalid type renaming")

    def move(i):
        require(type(i) is int and i in crate.ids, "unresolved interned type", i)
        return numbering[i]

    def visit(obj):
        if isinstance(obj, list):
            for item in obj:
                visit(item)
        elif isinstance(obj, dict):
            if "HashConsedValue" in obj:
                require(len(obj) == 1, "unexpected type definition")
                pair = obj["HashConsedValue"]
                pair[0] = move(pair[0])
                visit(pair[1])
            elif "Deduplicated" in obj:
                require(len(obj) == 1, "unexpected type reference")
                obj["Deduplicated"] = move(obj["Deduplicated"])
            else:
                for value in obj.values():
                    visit(value)

    visit(crate.mod)
    updated = {}
    find_cons(crate.mod, updated)
    require(updated == {move(i): v for i, v in crate.ids.items()}, "inconsistent type table")
    crate.ids = updated


@dataclass(frozen=True)
class Function:
    key: str
    full_name: str
    blocks: list
    locals: list
    source: str
    arity: int


class Crate:
    def __init__(self, file):
        with file.open() as stream:
            data = json.load(stream)
        require(data["charon_version"] == "0.1.223" and data["has_errors"] is False, file)
        self.mod = data["translated"]
        opts = self.mod["options"]
        require(opts["ullbc"] and not opts["skip_borrowck"] and not opts["no_typecheck"], file)
        target = self.mod["target_information"]
        require(len(target) == 1 and target[0]["value"]["target_pointer_size"] == 8 and
                target[0]["value"]["is_little_endian"], target)
        self.ids = {}
        find_cons(self.mod, self.ids)
        self.functions = self.mod["fun_decls"]
        self.types = self.mod["type_decls"]

    def resolve(self, value):
        if "HashConsedValue" in value:
            return value["HashConsedValue"][1]
        if "Deduplicated" in value:
            return self.ids[value["Deduplicated"]]
        return value

    def ty_name(self, ty):
        value = self.resolve(ty)
        if "Adt" in value and "Adt" in value["Adt"]["id"]:
            return path(self.types[value["Adt"]["id"]["Adt"]])
        return str(value)[:90]

    def callee(self, c):
        func = c["func"].get("Regular", {}).get("kind", {})
        if "Fun" in func and "Regular" in func["Fun"]:
            return path(self.functions[func["Fun"]["Regular"]])
        if "Trait" in func:
            ref, i = func["Trait"]
            index = self.resolve(ref)["trait_decl_ref"]["skip_binder"]["id"]
            name = path(self.mod["trait_decls"][index])
            return name + "::" + self.mod["assoc_item_names"][index]["methods"][i]
        return "<indirect>"

    def read(self, key, suffix):
        fs = [f for f in self.functions if f and "Unstructured" in f["body"]
              and path(f).endswith("::" + suffix)]
        require(len(fs) == 1, key, suffix, [path(f) for f in fs])
        f = fs[0]
        require(self.ty_name(f["signature"]["output"]) == "core::result::Result",
                key, self.ty_name(f["signature"]["output"]))
        body = f["body"]["Unstructured"]
        source = f["item_meta"]["source_text"]
        require(source and "fn " in source, key, "missing source text")
        return Function(key, path(f), body["body"], body["locals"]["locals"],
                        source, len(f["signature"]["inputs"]))


def normal(t):
    """List every possible normal successor, including default cases."""
    if isinstance(t, str):
        require(t in {"Return", "UnwindResume"}, t)
        return []
    k, v = next(iter(t.items()))
    if k == "Abort":
        return []
    if k in {"Goto", "Drop", "Assert", "Call"}:
        return [v["target"]]
    require(k == "Switch", t)
    targets = v["targets"]
    if "If" in targets:
        return targets["If"]
    _, arms, other = targets["SwitchInt"]
    return [i for _, i in arms] + [other]


def reachable(f):
    found, todo = set(), [0]
    while todo:
        i = todo.pop()
        if i in found:
            continue
        require(0 <= i < len(f.blocks), i)
        found.add(i)
        todo.extend(normal(f.blocks[i]["terminator"]["kind"]))
    return sorted(found)


def numbered(f, crate):
    """The ordinal is the source position order among identical callees."""
    calls = defaultdict(list)
    for i in reachable(f):
        term = f.blocks[i]["terminator"]
        if "Call" in term["kind"]:
            name = crate.callee(term["kind"]["Call"]["call"])
            pos = term["span"]["data"]["beg"]
            calls[name].append((pos["line"], pos["col"], i))
        elif term["kind"] == "Return":
            calls["mir::return"].append((term["span"]["data"]["beg"]["line"], 0, i))
        elif "Switch" in term["kind"]:
            switch = term["kind"]["Switch"]
            slot = variable(switch["discr"])
            if slot is None or "If" not in switch["targets"]:
                continue
            assignments = [s["kind"]["Assign"] for s in f.blocks[i]["statements"]
                           if "Assign" in s["kind"]]
            if not assignments or local(assignments[-1][0]) != slot:
                continue
            test = assignments[-1][1].get("BinaryOp")
            if test is None:
                continue
            op, x, y = test
            if op == "Ne" and all(variable(obj) is not None and
                                  crate.resolve(f.locals[variable(obj)]["ty"]) ==
                                  {"Literal": {"UInt": "Usize"}} for obj in (x, y)):
                calls["mir::dimension"].append((term["span"]["data"]["beg"]["line"], 0, i))
            if op == "Ne" and "Copy" in y and "Global" in y["Copy"]["kind"]:
                idx = y["Copy"]["kind"]["Global"]["id"]
                name = path(crate.mod["global_decls"][idx])
                if name.endswith(("::PROTOCOL_VERSION_GKR_VIRTUAL", "::PROTOCOL_VERSION_GKR_PREFIX")):
                    calls["mir::version"].append((term["span"]["data"]["beg"]["line"], 0, i))
            if (op == "Gt" and y.get("Const", {}).get("kind") ==
                    {"Literal": {"Scalar": {"Unsigned": ["Usize", "0"]}}}):
                if len(assignments) < 2 or variable(x) != local(assignments[-2][0]):
                    continue
                use = assignments[-2][1].get("Use")
                src = variable(use[0]) if use else None
                if src is not None and f.locals[src]["name"] == "borrow_len":
                    calls["mir::empty_trailer"].append((term["span"]["data"]["beg"]["line"], 0, i))
    return {i: (name, j, line) for name, sites in calls.items()
            for j, (line, _, i) in enumerate(sorted(sites))}


def pick(f, crate, spec):
    # Markers are a full name suffix with an optional zero-based occurrence.
    # A plus marks an unconditional visit. A bang marks a true predicate.
    ids = numbered(f, crate)
    selected, names, plan = {}, {}, []
    for loops, need in spec:
        stage = []
        for group in (loops, need):
            letters = []
            for token in group.split():
                action = {"+": "visit", "!": "predicate"}.get(token[0], "call")
                suffix, _, which = token.lstrip("+!").partition("@")
                hits = [(i, target, line) for i, (target, index, line) in ids.items()
                        if target.endswith("::" + suffix) and (not which or index == int(which))]
                require(hits, f.key, token, "missing callee")
                require(len({name for _, name, _ in hits}) == 1, token, hits)
                letter = names.setdefault(token, len(names) + 1)
                for i, name, line in hits:
                    rec = (action, letter, name, line)
                    require(selected.setdefault(i, rec) == rec, f.key, token, i)
                letters.append(letter)
            stage.append(letters)
        require(stage[1] and not set(stage[1]) & set(stage[0]), f.key, stage)
        plan.append(stage)
    return plan, selected, names


def assign(crate, dst, exp):
    d = local(dst)
    if d is None:
        return ("unknown", root(dst))
    if "Use" in exp and (s := variable(exp["Use"][0])) is not None:
        return ("copy", d, s)
    if "Discriminant" in exp and (s := local(exp["Discriminant"])) is not None:
        return ("copy", d, s)
    if "Aggregate" in exp and "Adt" in exp["Aggregate"][0]:
        ref, variant, _ = exp["Aggregate"][0]["Adt"]
        if "Adt" in ref["id"] and path(crate.types[ref["id"]["Adt"]]) == "core::result::Result":
            require(variant in (0, 1), variant)
            return ("set", d, variant == 0)
    return ("unknown", d)


def classify_call(crate, f, i, c, sel):
    dst = local(c["dest"])
    if dst is None:
        require(i not in sel, i)
        return [("unknown", root(c["dest"]))]
    name = crate.callee(c)
    if i in sel:
        action, letter, _, _ = sel[i]
        if action == "visit":
            return [("visit", letter), ("unknown", dst)]
        ty = crate.ty_name(f.locals[dst]["ty"])
        require(ty == "core::result::Result" or "Bool" in ty,
                f.key, name, i, ty, "expected result or boolean")
        require(action != "predicate" or "Bool" in ty, f.key, name, ty)
        return [(action, letter, dst)]
    if name in {"core::result::impl::expect", "core::result::impl::unwrap"}:
        src = variable(c["args"][0])
        if src is not None:
            require(crate.ty_name(f.locals[src]["ty"]) == "core::result::Result", name, src)
            # An Err panics and cannot have a normal return.
            return [("guard", src, True), ("unknown", dst)]
    if name == "core::result::impl::from_residual":
        return [("set", dst, False)]
    if name in {"core::result::impl::map_err", "core::result::impl::branch",
                "core::result::impl::map", "core::result::impl::inspect"}:
        src = variable(c["args"][0])
        if src is not None:
            require(crate.ty_name(f.locals[src]["ty"]) == "core::result::Result", name, src)
            return [("copy", dst, src)]
    return [("unknown", dst)]


def branches(t, tracked):
    if t == "Return":
        return [(("guard", 0, True), 0)]
    succ = normal(t)
    if "Switch" in t:
        s = t["Switch"]
        slot = variable(s["discr"])
        if slot in tracked:
            targets = s["targets"]
            if "If" in targets:
                a, b = targets["If"]
                return [(("guard", slot, False), a+1), (("guard", slot, True), b+1)]
            _, cases, other = targets["SwitchInt"]
            def zero(raw):
                value = next(iter(raw["Scalar"].values()))
                return int(value[1]) == 0
            arms = [(("guard", slot, zero(k)), b+1) for k, b in cases]
            default = ("guard", slot, False) if any(zero(k) for k, _ in cases) else ("skip",)
            return arms + [(default, other+1)]
    return [(("skip",), b+1) for b in succ]


def graph(crate, f, sel, sinks=None, check_result=True, hints=None):
    # Track the return place and the forward copies of observed tags.
    # An unknown write or a fresh storage lifetime havocs its destination.
    vertices = reachable(f)
    ops = defaultdict(list)
    tracked, borrowed = {0}, set()
    for i in vertices:
        b = f.blocks[i]
        for st in b["statements"]:
            k = st["kind"]
            if "Assign" in k:
                place, value = k["Assign"]
                ops[i].append(assign(crate, place, value))
                if "Ref" in value and value["Ref"]["kind"] != "Shared":
                    borrowed.add(root(value["Ref"]["place"]))
                if "RawPtr" in value:
                    borrowed.add(root(value["RawPtr"]["place"]))
            elif "StorageLive" in k:
                ops[i].append(("unknown", k["StorageLive"]))
            elif "StorageDead" not in k and "PlaceMention" not in k:
                require(k == "Nop", f.key, i, k)
        t = b["terminator"]["kind"]
        if "Call" in t:
            ops[i] += classify_call(crate, f, i, t["Call"]["call"], sel)
        elif i in sel:
            action, letter, method, _ = sel[i]
            if method in {"mir::version", "mir::dimension"}:
                require(action == "call", method)
                slot = variable(t["Switch"]["discr"])
                require(ops[i].pop() == ("unknown", slot), i)
                ops[i].append(("call", letter, slot))
            elif method == "mir::return":
                require(action == "visit", method)
                ops[i].append(("visit", letter))
            else:
                require(method == "mir::empty_trailer" and action == "visit", method)
        for op in ops[i]:
            if op[0] in {"call", "predicate"}:
                tracked.add(op[2])
    while True:
        before = len(tracked)
        for group in ops.values():
            for op in group:
                if op[0] == "copy" and op[2] in tracked:
                    tracked.add(op[1])
        if len(tracked) == before:
            break
    require(not (borrowed & tracked), f.key, "mutable borrow of tracked tag", borrowed & tracked)

    edges = []
    serial = len(f.blocks) + 1
    if hints is not None:
        hints["tracked"] = tracked
    for i in vertices:
        if hints is not None:
            hints[i] = serial
        t = f.blocks[i]["terminator"]["kind"]
        code = []
        for op in ops[i]:
            if op[0] not in {"visit", "call", "predicate"} and op[1] not in tracked:
                continue
            if op[0] == "copy" and op[2] not in tracked:
                op = ("unknown", op[1])
            code.append(op)
        # For helper methods keep all normal returns, regardless of
        # status. Only monitored Result-returning entries require Ok.
        ends = [(("skip",), 0)] if t == "Return" and not check_result else branches(t, tracked)
        if i in sel and sel[i][2] == "mir::empty_trailer":
            require(ends[1][0] == ("skip",), ends)
            ends[1] = (("visit", sel[i][1]), ends[1][1])
        if not ends:
            continue
        if len(ends) == 1 and ends[0][0] == ("skip",) and code:
            ends = [(code.pop(), ends[0][1])]
        here = i + 1
        for op in code:
            edges.append((here, op, serial))
            here = serial
            serial += 1
        if sinks is not None and "Switch" in t:
            sinks[i] = [(here, dest) for _, dest in ends]
        for op, dest in ends:
            edges.append((here, op, dest))
    return edges
