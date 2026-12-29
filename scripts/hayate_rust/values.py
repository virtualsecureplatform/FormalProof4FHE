"""The immutable local equations of the concrete verifier bodies.

This is a separate traversal from the expanded argument extractor.
Equations use Rust local numbers, not recursively substituted terms.
Unobserved operands and writes through aliases are not given values.
"""
from collections import defaultdict
import json

from .arguments import Operands
from .project import local, normal, path, reachable, require, root, variable


OPAQUE = ("opaque",)
RESULT = "core::result::Result"
OPTION = "core::option::Option"
FLOW = "core::ops::control_flow::ControlFlow"


def fields(values):
    if not values:
        return ("empty",)
    if len(values) == 1:
        return ("prepend", values[0], ("empty",))
    *xs, x, y = values
    tail = ("pair", x, y)
    for v in reversed(xs):
        tail = ("prepend", v, tail)
    return tail


def point(i):
    return 2*i if i >= 0 else -2*i-1


class Equations:
    def __init__(self, c, item):
        self.c = c
        f, _, _, sel, _, args, guards = item
        self.f, self.sel, self.args, self.guards = f, sel, args, guards
        self.reflection = Operands(c, f, sel)
        self.writes = defaultdict(list)
        self.aliased = set()
        self.cache = {}
        for d in range(f.arity):
            self.writes[d+1].append((-1, "input", ("arg", d)))
        for i in reachable(f):
            b = f.blocks[i]
            for st in b["statements"]:
                if "Assign" not in st["kind"]:
                    continue
                lhs, rhs = st["kind"]["Assign"]
                self.add(i, lhs, "assign", rhs)
                if "Ref" in rhs and rhs["Ref"]["kind"] != "Shared":
                    self.aliased.add(root(rhs["Ref"]["place"]))
                if "RawPtr" in rhs:
                    self.aliased.add(root(rhs["RawPtr"]["place"]))
            if "Call" in self.end(i):
                call = self.end(i)["Call"]["call"]
                self.add(i, call["dest"], "call", call)
        self.join = {}

    def add(self, i, dest, kind, expr):
        d = local(dest)
        if d is not None:
            self.writes[d].append((i, kind, expr))
        else:
            self.aliased.add(root(dest))

    def end(self, i):
        return self.f.blocks[i]["terminator"]["kind"]

    def place(self, p):
        k = p["kind"]
        if "Local" in k:
            return ("reg", k["Local"])
        if "Global" in k:
            # The independently checked parameter instance has degree six.
            value = self.reflection.place(p)
            if value == ("named", "algebra::extension::binomial_extension::impl::D#1") and (
                    self.f.key in ("plainContext", "liftContext")):
                return ("size", 6)
            return value or OPAQUE
        if "Projection" not in k:
            return OPAQUE
        parent, proj = k["Projection"]
        v = self.place(parent)
        if proj == "Deref":
            ty = self.c.resolve(parent["ty"])
            if "Ref" in ty and ty["Ref"][2] == "Shared":
                return ("deref", v)
            return OPAQUE
        if "Index" in proj and not proj["Index"]["from_end"]:
            return ("idx", v, self.operand(proj["Index"]["offset"]))
        if "Field" not in proj:
            return OPAQUE
        meta, field = proj["Field"]
        if "Adt" in meta:
            idx, variant = meta["Adt"]
            ty = path(self.c.types[idx])
            if variant == 0 and field == 0 and ty in (RESULT, FLOW):
                return ("payload", v)
            if variant == 1 and field == 0 and ty == OPTION:
                if self.f.key in ("direct", "fused", "prefixed") and (
                        v[0] == "reg" and self.lifted(v[1])):
                    return ("liftPayload", v)
        return ("field", field, v)

    def lifted(self, slot):
        writes = self.writes[slot]
        if len(writes) == 1 and writes[0][1] == "call":
            return self.c.callee(writes[0][2]) == "pcs::matrix_weighted::whir::impl::lift_logical_rows"
        return False

    def operand(self, obj):
        for kind in ("Move", "Copy"):
            if kind in obj:
                return self.place(obj[kind])
        # Constants have no local dependencies. This also distinguishes
        # zero-sized mapper items with the same signature.
        return self.reflection.operand(obj) or OPAQUE

    def assigned(self, expr):
        if "Use" in expr:
            return self.operand(expr["Use"][0])
        if "Ref" in expr and expr["Ref"]["kind"] == "Shared":
            return ("shared", self.place(expr["Ref"]["place"]))
        if "Discriminant" in expr:
            return ("discriminant", self.place(expr["Discriminant"]))
        if "BinaryOp" in expr:
            op, x, y = expr["BinaryOp"]
            a, b = self.operand(x), self.operand(y)
            if isinstance(op, dict):
                name, check = next(iter(op.items()))
                if check == "Wrap" and name in {"Add", "Mul", "Sub", "Shl"}:
                    return (name.lower(), a, b)
                if op == {"Div": "UB"}:
                    return ("quotient", a, b)
            if op == "Ne":
                return ("unequal", a, b)
            if op == "Ge":
                return ("ge", a, b)
            if op == "Gt" and b == ("size", 0):
                return ("positive", a)
            if op == "Lt" and b[0] == "size" and b[1] > 0:
                return ("less", a, b[1])
        if "UnaryOp" in expr:
            op, x = expr["UnaryOp"]
            cast = op.get("Cast", {}) if isinstance(op, dict) else {}
            if "Scalar" in cast:
                before, after = cast["Scalar"]
                if before == {"UInt": "Usize"} and after == {"UInt": "U32"}:
                    return ("u32", self.operand(x))
                if [before, after] in [[{"UInt": "Usize"}, {"UInt": "U64"}],
                                       [{"UInt": "U32"}, {"UInt": "Usize"}]]:
                    return ("widen", self.operand(x))
            if "Unsize" in cast:
                src, dest, _ = cast["Unsize"]
                s, t = self.c.resolve(src), self.c.resolve(dest)
                if "Ref" in s and "Ref" in t and s["Ref"][2] == t["Ref"][2] == "Shared":
                    ty = self.c.resolve(s["Ref"][1])
                    if "Array" in ty and "Slice" in self.c.resolve(t["Ref"][1]):
                        size = ty["Array"][1]["kind"].get("Literal", {})
                        if size.get("Scalar", {}).get("Unsigned") == ["Usize", "0"]:
                            return ("empty",)
                        return ("slice", self.operand(x))
        if "Aggregate" not in expr:
            return OPAQUE
        kind, parts = expr["Aggregate"]
        if "Array" in kind:
            octets = [p.get("Const", {}).get("kind", {}).get("Literal", {})
                      .get("Scalar", {}).get("Unsigned") for p in parts]
            if octets and all(x and x[0] == "U8" for x in octets):
                return ("bytes", tuple(int(x[1]) for x in octets))
            return fields(list(map(self.operand, parts)))
        if "Adt" in kind:
            typ, variant, _ = kind["Adt"]
            if "Adt" in typ["id"]:
                name = path(self.c.types[typ["id"]["Adt"]])
                if name == RESULT:
                    return ("ok", self.operand(parts[0])) if variant == 0 else ("error",)
                if name == OPTION:
                    return ("someValue", self.operand(parts[0])) if variant == 1 else ("absent",)
            return fields(list(map(self.operand, parts)))
        return OPAQUE

    def called(self, i, call):
        if i in self.args and self.args[i][1] is not None:
            return ("ret", self.args[i][1])
        name = self.c.callee(call)
        args = call["args"]
        op = name.split("::")[-1]
        if name == "core::result::impl::from_residual":
            return ("error",)
        if name in ("alloc::vec::impl::new",) and not args:
            return ("empty",)
        if name == "alloc::string::impl::to_string":
            # Only a reflected Goldilocks modulus is used.
            require(self.reflection.operand(args[0]) ==
                    ("named", "algebra::goldilocks::impl::MODULUS_VALUE"))
            return ("bytes", tuple(b"18446744069414584321"))
        if not args:
            return OPAQUE
        v = self.operand(args[0])
        view = {
            "core::array::impl::as_slice": "slice",
            "alloc::vec::impl::as_slice": "slice",
            "alloc::vec::impl::deref": "deref",
            "alloc::borrow::impl::deref": "deref",
            "snarks::virtual_schedule::accumulator_slices": "slice",
            "rayon::range::impl::into_par_iter": "range",
            "core::result::impl::map_err": "mapErr",
            "core::result::impl::inspect": "inspect",
            "core::result::impl::branch": "branch",
            "core::option::impl::ok_or_else": "orElse",
            "core::num::impl::ilog2": "logTwo",
            "core::num::impl::next_power_of_two": "rounded",
            "core::num::impl::checked_ilog2": "checkedLog",
            "alloc::vec::impl::len": "length",
            "core::slice::impl::len": "length",
            "core::option::impl::is_some": "present",
            "pcs::whir::impl::num_rounds": "roundCount",
            "pcs::matrix_weighted::whir::impl::lift_logical_rows": "lifted",
        }
        if name in view:
            return (view[name], v)
        binary = {
            "core::num::impl::checked_add": "checkedAdd",
            "core::num::impl::saturating_sub": "saturated",
            "pcs::whir::impl::domain_generator": "generator",
            "pcs::whir::impl::round_vars": "remaining",
            "pcs::whir::impl::domain_bits": "width",
            "alloc::vec::impl::index": "index",
            "core::slice::impl::index": "idx",
        }
        if name in binary:
            return (binary[name], v, self.operand(args[1]))
        if op in ("width", "num_vars"):
            # The separate accessor inspection checks all forwarding
            # shims down to a particular numbered field.
            projection = self.reflection.projection(call, name)
            require(projection and projection[0] == "field", self.f.key, i, name)
            return ("field", projection[1], v)
        return OPAQUE

    def arms(self, tag, *, choice):
        key = (tag, choice)
        if key in self.join:
            return self.join[key]
        reached, todo = set(), [0]
        while todo:
            i = todo.pop()
            if i in reached:
                continue
            reached.add(i)
            e = self.end(i)
            next_blocks = normal(e)
            if "Switch" in e:
                targets = e["Switch"]["targets"]
                decision = self.reflection.decision(i)
                if decision == (tag, 1) and "If" in targets:
                    next_blocks = [targets["If"][int(not choice)]]
                if decision == (tag, None) and "SwitchInt" in targets:
                    _, cases, other = targets["SwitchInt"]
                    [(value, yes)] = cases
                    require(int(next(iter(value["Scalar"].values()))[1]) == 1)
                    next_blocks = [yes if choice else other]
                if tag == ("zero",) and decision == (("arg", 6), 0):
                    next_blocks = [targets["If"][int(not choice)]]
            todo.extend(next_blocks)
        self.join[key] = reached
        return reached

    def definition(self, d):
        if d in self.cache:
            return self.cache[d]
        if d in self.aliased:
            return OPAQUE
        def rhs(i, kind, v):
            if kind == "input":
                return v
            return self.assigned(v) if kind == "assign" else self.called(i, v)
        writes = self.writes[d]
        if d == 0 and self.f.key == "beep":
            valid = self.arms(("zero",), choice=True)
            writes = [w for w in writes if w[0] in valid]
        vals = [(i, rhs(i, kind, v)) for i, kind, v in writes]
        if d == 0:
            vals = [(i, v) for i, v in vals if v[0] != "error"]
        roots = {v for _, v in vals}
        value = OPAQUE
        if len(roots) == 1:
            value, = roots
        elif self.f.key == "dispatch" and vals and all(v[0] == "shared" for _, v in vals):
            value = vals[0][1]
            for _, alternative in vals[1:]:
                value = ("common", value, alternative)
        elif len(vals) == 2 and self.f.key in (
                "batchPair", "batchSingle", "algebra", "stackedAlgebra"):
            tag = ("ret", 4) if self.f.key.startswith("batch") else ("arg", 6)
            sides = []
            for yes in (True, False):
                found = self.arms(tag, choice=yes)
                matching = [v for i, v in vals if i in found]
                if len(matching) != 1:
                    break
                sides.append(matching[0])
            if len(sides) == 2:
                value = ("select", tag, *sides)
        self.cache[d] = value
        return value

    def branch(self, i):
        switch = self.end(i)["Switch"]
        slot = variable(switch["discr"])
        if slot is None or slot in self.aliased or len(self.writes[slot]) != 1:
            return OPAQUE
        _, kind, v = self.writes[slot][0]
        if "If" in switch["targets"]:
            if kind == "call" and self.c.callee(v) in (
                    "core::slice::impl::is_empty", "alloc::vec::impl::is_empty"):
                return ("length", self.operand(v["args"][0]))
            if kind == "call" and self.c.callee(v) in (
                    "core::option::impl::is_some", "core::option::impl::is_none"):
                return self.operand(v["args"][0])
            if kind == "assign" and "BinaryOp" in v and v["BinaryOp"][0] == "Eq":
                return self.operand(v["BinaryOp"][1])
            # A copied is_some boolean is observed through the
            # discriminant of the original Option.
            if self.f.key == "prefixed" and self.reflection.value(slot) and (
                    self.reflection.value(slot)[0] == "liftFlag"):
                return ("liftFlag", ("reg", slot))
        return ("reg", slot)

    def argument(self, i):
        name = self.sel[i][2]
        expected = self.args[i][0]
        if name == "mir::return":
            return [(("zeroResult" if self.f.key == "beep" else "result"), ("reg", 0))] if expected else []
        if i < 0:
            # Keep the same observation mask as the enclosing parallel call.
            capture = self.operand(self.end(-1-i)["Call"]["call"]["args"][1])
            return [capture if expected[0] else OPAQUE, OPAQUE]
        if name.startswith("mir::"):
            _, *args = self.f.blocks[i]["statements"][-1]["kind"]["Assign"][1]["BinaryOp"]
        else:
            args = self.end(i)["Call"]["call"]["args"]
        require(len(args) == len(expected), self.f.key, name)
        items = []
        for raw, spec in zip(args, expected):
            if not spec:
                items.append(OPAQUE)
                continue
            term = self.operand(raw)
            if spec[0] == "firstOracle":
                term = ("firstOracle", ("field", 0, ("field", 0, term)))
            items.append(term)
        return items

    def terms(self, sinks):
        points = {src: i for i, targets in sinks.items() for src, _ in targets}
        ops = {point(i): self.argument(i) for i in self.sel}
        tests = {src: self.branch(points[src]) for src, *_ in self.guards}
        depth = {}

        def measure(term):
            tag, *children = term
            if tag == "reg":
                i, = children
                if i not in depth:
                    depth[i] = None
                    depth[i] = 1 + measure(self.definition(i))
                require(depth[i] is not None, self.f.key, "circular reference", i)
                return depth[i]
            if tag == "bytes":
                return 0
            return max((measure(v) for v in children if isinstance(v, tuple)), default=0)

        for args in ops.values():
            for v in args:
                measure(v)
        for v in tests.values():
            measure(v)
        return (max(depth.values(), default=0),
                {i: self.definition(i) for i in depth}, ops, tests)


def render(t):
    tag, *vs = t
    if tag in ("opaque", "empty", "absent"):
        return "." + tag
    if tag in ("arg", "reg", "ret", "size", "named", "bytes", "flag"):
        return "." + tag + " " + json.dumps(vs[0], separators=(",", ":"))
    if tag == "field":
        return f".field {vs[0]} ({render(vs[1])})"
    if tag == "less":
        return f".less ({render(vs[0])}) {vs[1]}"
    if tag == "select":
        return ".select " + " ".join("(" + render(v) + ")" for v in vs)
    op = "unary" if len(vs) == 1 else "binary"
    return "." + op + " ." + tag + " " + " ".join("(" + render(v) + ")" for v in vs)


def typed_table(name, data):
    many = name == "arguments"
    if many:
        def show(xs):
            return "[" + ",".join(render(x) for x in xs) + "]"
    else:
        show = render
    typ, default = ("List Term", "[]") if many else ("Term", ".opaque")
    yield f"def {name} : Nat → {typ}"
    for d, term in sorted(data.items()):
        yield f"  | {d} => {show(term)}"
    yield "  | _ => " + default


def section(f, info):
    depth, locals_, operands, guards = info
    return "\n".join([
        "namespace " + f.key,
        *typed_table("definitions", locals_),
        *typed_table("arguments", operands),
        *typed_table("observations", guards),
        f"def equations : Equations := ⟨{depth},definitions,arguments,observations⟩", "",
        "theorem recovered : HayateRustLocals.checked equations blocks = true :=",
        "  by decide +kernel", "",
        "end " + f.key, "",
    ])

NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, sections):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustLocals",
        "", "@[expose] public section",
        "-- Generated from local reads by scripts/check-hayate-source.py.",
        "namespace " + NS,
        "open HayateRustLocals", "",
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 30000000", "",
        *sections, "", "end " + NS, "",
    ])


def generate(modules, parts):
    files = {}
    for name, group in modules.items():
        label = name.capitalize()
        files["Locals" + label] = module(["Blocks" + label],
            [section(f, modules.equations[f.key]) for f, *_ in group])
    lines = ["def equations : Nat → Equations"]
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => {f.key}.equations")
    lines.extend([
        "  | _ => v16.equations", "",
        "theorem operands_checked (i : Nat) :",
        "    HayateRustLocals.checked (equations i) (methods i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.recovered")
    lines.append(f"  | _+{len(parts)} => exact v16.recovered")
    files["Locals"] = module(["Blocks", *files], lines)
    return files
