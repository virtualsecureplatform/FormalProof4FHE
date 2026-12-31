"""Read normal ULLBC bodies before projecting the monitored instructions.

Keep the numbers of the original Charon types, declarations, locals,
blocks and unwind targets. The kernel projection uses the syntax and
the site labels separately. Region arguments and spans are omitted.
"""

from contextvars import ContextVar
import json

from . import dispatch, effects, mir
from .foreign import rust_type, type_key
from .project import Function, local, path, reachable, require


def single(obj):
    require(isinstance(obj, dict) and len(obj) == 1, "ULLBC constructor", obj)
    return next(iter(obj.items()))


def nat(x):
    require(type(x) is int and x >= 0, "natural number", x)
    return str(x)


# Crate-local numbers are the only symbols that can change when Charon
# extracts the same body as part of another release call graph. Record
# their positions separately from literal values, locals and block labels.
symbol_map = ContextVar("symbol_map", default=None)


def symbol(space, x):
    convert = symbol_map.get()
    return nat(convert(space, x) if convert else x)


def flag(b):
    require(type(b) is bool, "Boolean", b)
    return str(b).lower()


def variant(x):
    return "none" if x is None else f"(some {nat(x)})"


def ty(t):
    tag, x = single(t)
    require(tag in ("HashConsedValue", "Deduplicated"), "type reference", tag)
    return symbol("type", x[0] if tag == "HashConsedValue" else x)


def uint(bits):
    require(bits in ("U8", "U32", "U64", "U128", "Usize"), "integer width", bits)
    return "." + bits.lower()


def decimal(raw, width):
    require(type(raw) is str and raw.isascii() and raw.isdecimal(), "integer literal", raw)
    n = int(raw)
    require(n < 2**width and raw == str(n), "literal out of range or noncanonical", raw)
    return raw


def natural(x):
    raw = x["kind"]["Literal"]["Scalar"]
    size, n = raw["Unsigned"]
    require(size == "Usize", "usize literal", x)
    return decimal(n, 64)


def function(fn):
    return symbol("function", fn["kind"]["Fun"]["Regular"])


def literal(c):
    tag, v = single(c["kind"])
    if tag == "Literal":
        name, data = single(v)
        if name == "Bool":
            return ".bool " + flag(data)
        if name == "Str":
            require(isinstance(data, str), "string", v)
            return ".text " + json.dumps(data, ensure_ascii=False)
        require(name == "Scalar" and set(data) == {"Unsigned"}, "unsigned literal", v)
        size, n = data["Unsigned"]
        suffix = uint(size)
        bits = 64 if size == "Usize" else int(size[1:])
        return f".uint {suffix} {decimal(n, bits)}"
    if tag == "FnDef":
        return ".function " + function(v)
    require(tag == "Adt" and v == [None, []], "unit literal", c)
    return ".unit"


def index(obj):
    require(obj["from_end"] is False, "reversed ULLBC index")
    tag, x = single(obj["offset"])
    if tag == "Const":
        return f".fixed {natural(x)} {ty(x['ty'])}"
    require(tag == "Copy" and set(x["kind"]) == {"Local"}, "index operand", obj)
    return f".copy {nat(local(x))} {ty(x['ty'])}"


def place(p):
    t = ty(p["ty"])
    tag, x = single(p["kind"])
    if tag == "Local":
        return f"(.slot {nat(x)} {t})"
    if tag == "Global":
        return f"(.global {symbol('global', x['id'])} {t})"
    require(tag == "Projection", "place", tag)
    root, projection = x
    base = place(root)
    if projection == "Deref":
        return f"(.deref {base} {t})"
    if projection == "PtrMetadata":
        return f"(.metadata {base} {t})"
    proj, data = single(projection)
    if proj == "Index":
        return f"(.index {base} ({index(data)}) {t})"
    require(proj == "Field", "projection", projection)
    layout, slot = data
    key, form = single(layout)
    if key == "Tuple":
        kind = ".tuple " + nat(form)
    else:
        require(key == "Adt", "field shape", layout)
        decl, case = form
        kind = f".adt {symbol('adt', decl)} {variant(case)}"
    return f"(.field {base} ({kind}) {nat(slot)} {t})"


def operand(x):
    tag, v = single(x)
    if tag == "Const":
        return f"(.lit ({literal(v)}) {ty(v['ty'])})"
    require(tag in ("Copy", "Move"), "operand", x)
    return f"(.{tag.lower()} {place(v)})"


def operands(xs):
    return "[" + ",".join(map(operand, xs)) + "]"


BORROW = {"Shared": "shared", "Mut": "exclusive", "TwoPhaseMut": "twoPhase",
          "UniqueImmutable": "uniqueImmutable"}
BINARY = {"Offset": "offset", "BitOr": "bitOr", "BitAnd": "bitAnd", "BitXor": "bitXor",
          "Eq": "eq", "Ne": "ne",
          "Lt": "lt", "Le": "le", "Gt": "gt", "Ge": "ge"}


def binary(op):
    if isinstance(op, str):
        require(op in BINARY, "binary operator", op)
        return "." + BINARY[op]
    key, how = single(op)
    if key in ("Div", "Rem"):
        require(how == "UB", "division mode", op)
        return "." + key.lower()
    require(how == "Wrap" and key in ("Add", "Sub", "Mul", "Shl", "Shr"), "overflow mode", op)
    return ".wrap" + key


def cast(op):
    if op == "Not":
        return ".boolNot"
    tag, data = single(op)
    require(tag == "Cast", "unary operator", op)
    kind, xs = single(data)
    if kind == "Scalar":
        if xs == ["Bool", {"UInt": "U64"}]:
            return ".boolToU64"
        if xs == [{"UInt": "U64"}, {"Int": "I64"}]:
            return ".u64ToI64"
        require(isinstance(xs, list) and len(xs) == 2 and
                all(isinstance(t, dict) and set(t) == {"UInt"} for t in xs),
                "unsupported scalar cast", xs)
        return f".scalar {uint(xs[0]['UInt'])} {uint(xs[1]['UInt'])}"
    if kind == "RawPtr":
        return f".rawPtr {ty(xs[0])} {ty(xs[1])}"
    if kind == "Unsize":
        return f".unsize {ty(xs[0])} {ty(xs[1])} {natural(xs[2]['Length'])}"
    require(kind == "Transmute", "cast", op)
    return f".transmute {ty(xs[0])} {ty(xs[1])}"


def aggregate(obj):
    tag, x = single(obj)
    if tag == "Array":
        return f".array {ty(x[0])} {natural(x[1])}"
    require(tag == "Adt" and x[2] is None, "aggregate", obj)
    ident = x[0]["id"]
    if ident == "Tuple":
        require(x[1] is None, "tuple with variant", obj)
        return ".tuple"
    return f".data {symbol('adt', ident['Adt'])} {variant(x[1])}"


def value(obj):
    tag, x = single(obj)
    if tag == "Use":
        require(x[1] in ("Yes", "No"), "use flag", obj)
        return f".use {operand(x[0])} {flag(x[1] == 'Yes')}"
    if tag in ("Ref", "RawPtr"):
        args = place(x["place"]) + " " + operand(x["ptr_metadata"])
        if tag == "Ref":
            require(x["kind"] in BORROW, "borrow kind", obj)
            return ".ref ." + BORROW[x["kind"]] + " " + args
        require(x["kind"] == "Shared", "raw pointer", obj)
        return ".rawShared " + args
    if tag == "Discriminant":
        return ".discriminant " + place(x)
    if tag == "BinaryOp":
        # Powering, FFTs and the wide accumulators use nonnegative i32 shift counts.
        # Encode their identical u32 bits and retain the original type id.
        if x[0] in ({"Shl": "Wrap"}, {"Shr": "Wrap"}):
            count = x[2].get("Const", {})
            for n in ("1", "8", "12", "16", "30", "32", "64"):
                if count.get("kind") == {"Literal": {"Scalar": {"Signed": ["I32", n]}}}:
                    return (f".binary {binary(x[0])} {operand(x[1])} "
                            f"(.lit (.uint .u32 {n}) {ty(count['ty'])})")
        return f".binary {binary(x[0])} {operand(x[1])} {operand(x[2])}"
    if tag == "UnaryOp":
        return f".cast ({cast(x[0])}) {operand(x[1])}"
    if tag == "Repeat":
        return f".repeatValue {operand(x[0])} {ty(x[1])} {natural(x[2])}"
    require(tag == "Aggregate", "rvalue", tag)
    return f".aggregate ({aggregate(x[0])}) {operands(x[1])}"


def step(st):
    tag, x = single(st["kind"])
    if tag == "StorageLive":
        return ".live " + nat(x)
    if tag == "StorageDead":
        return ".dead " + nat(x)
    if tag == "PlaceMention":
        return ".mention " + place(x)
    require(tag == "Assign", "statement", st)
    return f".assign {place(x[0])} ({value(x[1])})"


def target(c, call):
    tag, x = single(call["func"])
    if tag == "Dynamic":
        return ".indirect " + operand(x)
    require(tag == "Regular", "target", tag)
    name = json.dumps(c.callee(call), ensure_ascii=False)
    if "Trait" in x["kind"]:
        ref, i = x["kind"]["Trait"]
        decl = c.resolve(ref)["trait_decl_ref"]["skip_binder"]["id"]
        return f".trait {symbol('trait', decl)} {nat(i)} {name}"
    return f".direct {function(x)} {name}"


def check(test):
    tag, x = single(test)
    if tag == "BoundsCheck":
        return f".bounds {operand(x['len'])} {operand(x['index'])}"
    require(tag in ("DivisionByZero", "RemainderByZero"), "assertion", tag)
    return (".division " if tag == "DivisionByZero" else ".remainder ") + operand(x)


def end(c, term):
    if term == "Return":
        return ".ret"
    tag, x = single(term)
    if tag == "Abort":
        require(x == "UndefinedBehavior" or isinstance(x, dict) and "Panic" in x, "abort", x)
        return ".abort " + flag(x != "UndefinedBehavior")
    if tag == "Switch":
        cond = operand(x["discr"])
        kind, arms = single(x["targets"])
        if kind == "If":
            require(len(arms) == 2, "Boolean branches", arms)
            return f".bool {cond} {nat(arms[0])} {nat(arms[1])}"
        require(kind == "SwitchInt" and len(arms) == 3 and
                arms[0] in ({"Int": "Isize"}, {"UInt": "Usize"}, {"UInt": "U8"}),
                "switch type", arms[0])
        unsigned = "UInt" in arms[0]
        expected = arms[0]["UInt" if unsigned else "Int"]
        width = {"U8": 8, "Usize": 64, "Isize": 63}[expected]
        branches = []
        for value0, dest in arms[1]:
            size, n = value0["Scalar"]["Unsigned" if unsigned else "Signed"]
            require(size == expected, "switch discriminant", value0)
            branches.append(f"({decimal(n, width)},{nat(dest)})")
        return f".switchInt {cond} [{','.join(branches)}] {nat(arms[2])}"
    if tag == "Goto":
        return ".jump " + nat(x["target"])
    cont = nat(x["target"]) + " " + nat(x["on_unwind"])
    if tag == "Drop":
        require(x["kind"] == "Precise", "drop", x)
        return f".drop {place(x['place'])} {function(x['fn_ptr'])} {cont}"
    if tag == "Assert":
        a = x["assert"]
        test = operand(a["cond"]) + " " + flag(a["expected"])
        return f".check {test} ({check(a['check_kind'])}) {cont}"
    require(tag == "Call", "terminator", tag)
    call = x["call"]
    inv = f"⟨{place(call['dest'])},({target(c, call)}),{operands(call['args'])}⟩"
    return f".call {inv} {cont}"


def pointer_cast(c, lhs, rhs):
    """Recognize only the pointer-preserving box initialization casts."""
    if "UnaryOp" not in rhs:
        return
    op, arg = rhs["UnaryOp"]
    spec = op.get("Cast", {}) if isinstance(op, dict) else {}
    if "Transmute" not in spec:
        return
    src, dst = spec["Transmute"]
    mode, val = single(arg)
    require(mode == "Copy" and ty(val["ty"]) == ty(src) and ty(lhs["ty"]) == ty(dst),
            "transmute operand types")
    ptr = c.resolve(dst)
    require(c.ty_name(src) == "core::ptr::non_null::NonNull" and
            set(ptr) == {"RawPtr"} and ptr["RawPtr"][1] == "Shared" and
            c.ty_name(ptr["RawPtr"][0]) == "core::mem::maybe_uninit::MaybeUninit",
            "unsupported pointer conversion", src, dst)


def block(c, f, j):
    bb = f.blocks[j]
    lines = ",".join(map(step, bb["statements"]))
    ending = end(c, bb["terminator"]["kind"])
    return f"⟨{nat(j)},[{lines}],{ending}⟩"


def body(c, f, decl):
    slots = []
    for d, v in enumerate(f.locals):
        require(v["index"] == d, f.key, "local renumbering", d)
        slots.append(ty(v["ty"]))
    blocks = [block(c, f, j) for j in reachable(f)]
    return (f"⟨{symbol('function', decl['def_id'])},{nat(f.arity)},[{','.join(slots)}],\n"
            "  [" + ",\n   ".join(blocks) + "]⟩")


def labels(f, sites, arg_forms):
    refs = mir.site_forms(sites, arg_forms)
    lines = []
    for i, (action, _, name, _) in sorted(sites.items()):
        if i < 0:
            require(-i-1 in sites, f.key, "worker without caller", i)
            continue
        if name in ("mir::dimension", "mir::version"):
            action = "comparison"
        elif name == "mir::return":
            action = "result"
        elif name == "mir::empty_trailer":
            action = "trailer"
        else:
            require(not name.startswith("mir::") and action in ("visit", "call", "predicate"),
                    f.key, "site label", i, action, name)
        if -i-1 in refs:
            require(action == "call", f.key, "worker label", i)
            action = "worker"
        payload = refs[i] + (" " + refs[-i-1] if action == "worker" else "")
        lines.append(f"  | {i} => .{action} {payload}")
    if not lines:
        return "fun _ => .off"
    return "fun\n" + "\n".join(lines) + "\n  | _ => .off"


def module(imports, content):
    return "\n".join([
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation",
        *("public import " + mir.NS + "." + imp for imp in imports),
        "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace " + mir.NS, "",
        "open HayateRustUllbc HayateRustUllbcProjection",
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 38000000", "",
        *content, "", "end " + mir.NS, "",
    ])


def primitive(c, kind):
    ids = [k for k, v in c.ids.items() if v == {"Literal": kind}]
    require(len(ids) == 1, "ambiguous primitive type", kind, ids)
    return nat(ids[0])


def layout(c):
    result = "core::result::Result"
    decls = [i for i, item in enumerate(c.types) if item and path(item) == result]
    ids = [k for k, v in c.ids.items() if isinstance(v, dict) and "Adt" in v and
           isinstance(v["Adt"], dict) and "id" in v["Adt"] and
           isinstance(v["Adt"]["id"], dict) and v["Adt"]["id"].get("Adt") in decls]
    require(decls and ids, "missing Rust Result type")
    return module([], [
        "def releaseLayout : Layout where",
        f"  resultDecl d := {decls}.contains d",
        f"  resultType t := {sorted(ids)}.contains t",
        "  boolean := " + primitive(c, "Bool"),
        "  isize := " + primitive(c, {"Int": "Isize"}),
        "  unsigned",
        *(f"    | {uint(s)} => {primitive(c, {'UInt': s})}"
          for s in ("U8", "U32", "U64", "U128", "Usize")),
    ])


def section(f, ir, sites, arg_forms):
    return "\n".join([
        "namespace " + f.key,
        "def ullbc : Body :=", "  " + ir, "",
        "def labels : Nat → Hook := " + labels(f, sites, arg_forms), "",
        "theorem projected :",
        "    ullbc.blocks.map (compile releaseLayout labels) = blocks.blocks.map view := by",
        "  rfl",
        "theorem sourceOK : HayateRustUllbcValidation.valid releaseLayout labels ullbc = true := by",
        "  decide +kernel",
        "end " + f.key, "",
    ])


def programs(modules, parts):
    files = {"UllbcLayout": modules.ullbc_layout}
    for name, group in modules.items():
        label = name.capitalize()
        files["Ullbc" + label] = module(["UllbcLayout", "Blocks" + label], [
            section(f, modules.ullbc[f.key], sites, args)
            for f, _, _, sites, _, args, _ in group])
    keys = [f.key for f, *_ in parts]
    require(keys[0] == "v16", "default ULLBC method")
    lines = []
    for header, field in (("sourceBody : Nat → Body", "ullbc"),
                          ("siteHooks : Nat → Nat → Hook", "labels")):
        lines.append(f"def {header}")
        lines.extend(f"  | {i} => {key}.{field}" for i, key in enumerate(keys))
        lines.extend([f"  | _ => v16.{field}", ""])
    for prop, proof in (
        ("(sourceBody i).blocks.map (compile releaseLayout (siteHooks i)) =\n"
         "      (methods i).blocks.map view", "projected"),
        ("HayateRustUllbcValidation.valid releaseLayout (siteHooks i) (sourceBody i) = true",
         "sourceOK"),
    ):
        lines.extend([f"theorem {proof} (i : Nat) :", f"    {prop} := by", "  match i with"])
        lines.extend(f"  | {i} => exact {key}.{proof}" for i, key in enumerate(keys))
        lines.extend([f"  | _+{len(keys)} => exact v16.{proof}", ""])
    files["Ullbc"] = module(["Blocks", *files], lines)
    return files


def generate(modules, parts):
    files = programs(modules, parts)
    files["UllbcCoercions"] = modules.ullbc_coercions
    files["UllbcDigestAdapters"] = modules.ullbc_digest_adapters
    return files


def adt_id(c, t):
    tag, data = single(c.resolve(t))
    require(tag == "Adt" and set(data["id"]) == {"Adt"}, "incompatible copy", t)
    return data["id"]["Adt"]


def copy_layout(c, src, dst):
    """Return an explicit retagging only for identical Charon declarations."""
    if ty(src) == ty(dst) or type_key(c, src) == type_key(c, dst):
        return None
    a, b = adt_id(c, src), adt_id(c, dst)
    left, right = c.types[a], c.types[b]
    require(a != b and left["def_id"] == a and right["def_id"] == b and
            {**left, "def_id": b} == right and
            type_key(c, c.resolve(src)["Adt"]["generics"]) ==
            type_key(c, c.resolve(dst)["Adt"]["generics"]),
            "different copy layouts", a, b)
    return int(ty(src)), int(ty(dst)), a, b


def unsize(c, spec, src, dst):
    before, after, md = spec
    require(ty(before) == ty(src) and type_key(c, after) == type_key(c, dst),
            "unsize operand types")
    _, array, kind = c.resolve(before)["Ref"]
    _, view, target_kind = c.resolve(after)["Ref"]
    element, length = c.resolve(array)["Array"]
    target = c.resolve(view)["Slice"]
    require(kind == target_kind and type_key(c, element) == type_key(c, target) and
            natural(length) == natural(md["Length"]), "unsize layout", spec)


def layouts(c, modules):
    aliases, pointers = set(), set()
    for group in modules.values():
        for f, *_ in group:
            for j in reachable(f):
                for st in f.blocks[j]["statements"]:
                    if "Assign" not in st["kind"]:
                        continue
                    lhs, rhs = st["kind"]["Assign"]
                    if "Use" in rhs:
                        _, arg = single(rhs["Use"][0])
                        layout = copy_layout(c, arg["ty"], lhs["ty"])
                        if layout is not None:
                            aliases.add(layout)
                    if "UnaryOp" in rhs:
                        op, operand0 = rhs["UnaryOp"]
                        _, arg = single(operand0)
                        tag, cast0 = single(op["Cast"])
                        if tag == "Unsize":
                            unsize(c, cast0, arg["ty"], lhs["ty"])
                        elif tag == "Transmute":
                            pointer_cast(c, lhs, rhs)
                            pointers.add((int(ty(arg["ty"])), int(ty(lhs["ty"]))))
    return module([], [
        "def equivalentDecls : Nat → Nat → Option (Nat × Nat)",
        *(f"  | {src},{dst} => some ({a},{b})" for src, dst, a, b in sorted(aliases)),
        "  | _,_ => none", "",
        "def boxPointer : Nat → Nat → Bool",
        *(f"  | {src},{dst} => true" for src, dst in sorted(pointers)),
        "  | _,_ => false",
    ])


def implementations(c, modules, instances, calls):
    """Retain monomorphized trait dispatch, including the five support calls."""
    rows = {}
    for group in modules.values():
        for f, *_ in group:
            owner = instances[f.key]["def_id"]
            for j, dest in calls[f.key].items():
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                case = inv["func"].get("Regular", {}).get("kind", {})
                if "Trait" not in case:
                    continue
                ref, method = case["Trait"]
                trait = c.resolve(ref)["trait_decl_ref"]["skip_binder"]["id"]
                key = owner, j, trait, method
                require(key not in rows, f.key, j, "duplicate call site")
                require(dest is not None, f.key, j, "unresolved trait call")
                rows[key] = dest
    return module([], [
        "def traitImplementation : Nat → Nat → Nat → Nat → Option Nat",
        *(f"  | {','.join(map(nat, key))} => some {nat(dest)}"
          for key, dest in sorted(rows.items())),
        "  | _,_,_,_ => none",
    ])


def worker_signature(c, sig, worker):
    """Classify the two callback payloads. A moved closure becomes &self."""
    require(len(sig["inputs"]) == 2 and len(worker["inputs"]) == 2, "worker arguments")
    iterator, closure = sig["inputs"]
    this, arg = worker["inputs"]
    ref = c.resolve(this).get("Ref")
    require(ref and ref[2] == "Shared" and type_key(c, ref[1]) == type_key(c, closure),
            "worker receiver")
    require(type_key(c, sig["output"]) == type_key(c, worker["output"]), "worker result")
    pair = c.resolve(arg).get("Adt", {})
    require(pair.get("id") == "Tuple" and len(pair["generics"]["types"]) == 1,
            "worker argument tuple")
    x = c.resolve(pair["generics"]["types"][0])
    word = {"Literal": {"UInt": "Usize"}}
    if c.ty_name(iterator) == "rayon::range::Iter":
        require(x == word, "range worker index")
        return False
    require(c.ty_name(iterator) == "rayon::iter::enumerate::Enumerate", "worker iterator")
    item = x.get("Adt", {})
    require(item.get("id") == "Tuple" and len(item["generics"]["types"]) == 2,
            "worker enumerated item")
    index, element = item["generics"]["types"]
    ref = c.resolve(element).get("Ref")
    require(c.resolve(index) == word and ref and ref[2] == "Shared", "worker element")
    return True


PARALLEL_INPUTS = {
    "rayon::iter::impl::par_iter": "borrow",
    "rayon::iter::IndexedParallelIterator::enumerate": "enumerate",
    "rayon::range::impl::into_par_iter": "range",
}


def worker_type(c, ty, name):
    require(c.ty_name(ty) == name, "parallel type", name)
    decl = c.types[effects.adt(c, ty)]
    args = decl["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"]
    require(len(args) == (2 if name == "alloc::vec::Vec" else 1), "parallel type arguments")
    return args[0]


def producer(c, sig, kind):
    """Check the element type on both sides of each iterator conversion."""
    src, = sig["inputs"]
    dst = sig["output"]
    if kind == "borrow":
        ref = c.resolve(src).get("Ref")
        require(ref and ref[2] == "Shared", "parallel vector reference")
        before = worker_type(c, ref[1], "alloc::vec::Vec")
        after = worker_type(c, dst, "rayon::slice::Iter")
    elif kind == "enumerate":
        worker_type(c, src, "rayon::slice::Iter")
        before = src
        after = worker_type(c, dst, "rayon::iter::enumerate::Enumerate")
    else:
        require(kind == "range", "parallel input")
        before = worker_type(c, src, "core::ops::range::Range")
        after = worker_type(c, dst, "rayon::range::Iter")
        fields = c.types[effects.adt(c, src)]["kind"]["Struct"]
        word = {"Literal": {"UInt": "Usize"}}
        require(c.resolve(before) == word and [p["name"] for p in fields] == ["start", "end"]
                and all(c.resolve(p["ty"]) == word for p in fields), "parallel range layout")
    require(type_key(c, before) == type_key(c, after), "parallel element type")


def worker_item(c, sig, call, enumerated):
    """Match the worker's item to the concrete iterator instantiation."""
    result, unit, _ = dispatch.payload(c, (), sig["output"])
    require(result and unit, "parallel unit result")
    src = sig["inputs"][0]
    if enumerated:
        inner = worker_type(c, src, "rayon::iter::enumerate::Enumerate")
        element = worker_type(c, inner, "rayon::slice::Iter")
        pair, = c.resolve(call["inputs"][1])["Adt"]["generics"]["types"]
        _, ref = c.resolve(pair)["Adt"]["generics"]["types"]
        require(type_key(c, c.resolve(ref)["Ref"][1]) == type_key(c, element),
                "parallel worker item")
    else:
        index = worker_type(c, src, "rayon::range::Iter")
        require(c.resolve(index) == {"Literal": {"UInt": "Usize"}}, "parallel range item")


def workers(c, modules, instances, calls):
    """Resolve each Rayon declaration to its monomorphized Fn::call body."""
    rows, inputs, results, ranges = {}, {}, set(), set()
    private = {d["def_id"] for d in instances.values()}
    for group in modules.values():
        for f, *_ in group:
            for j, dest in calls[f.key].items():
                if dest is None:
                    continue
                name = path(c.functions[dest])
                if not name.startswith("rayon::"):
                    continue
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                sig = c.functions[dest]["signature"]
                require(dest not in private and name == c.callee(inv), f.key, j, "parallel call")
                if name != effects.PARALLEL:
                    kind = PARALLEL_INPUTS.get(name)
                    require(kind and len(inv["args"]) == 1 and "Move" in inv["args"][0],
                            f.key, j, "parallel conversion")
                    producer(c, sig, kind)
                    inputs[dest] = kind
                    if kind == "range":
                        ranges.add(effects.adt(c, sig["inputs"][0]))
                    continue
                require(len(inv["args"]) == 2 and all("Move" in arg for arg in inv["args"]) and
                        [type_key(c, arg["Move"]["ty"]) for arg in inv["args"]] ==
                        [type_key(c, t) for t in sig["inputs"]], f.key, j, "worker moves")
                fn = effects.parallel(c, instances[f.key], dest)
                require(fn in private, f.key, j, "missing worker")
                enumerated = worker_signature(c, sig, c.functions[fn]["signature"])
                worker_item(c, sig, c.functions[fn]["signature"], enumerated)
                results.add(effects.adt(c, sig["output"]))
                row = fn, effects.adt(c, sig["inputs"][1]), enumerated
                require(rows.setdefault(dest, row) == row, f.key, j, "worker mismatch")
    require(len(results) == len(ranges) == 1, "parallel result and range declarations")
    return module([], [
        f"def workerResult := {nat(next(iter(results)))}",
        f"def workerRange := {nat(next(iter(ranges)))}",
        "",
        "inductive Producer",
        "  | borrow | enumerate | range",
        "  deriving DecidableEq",
        "",
        "def workerProducer : Nat → Option Producer",
        *(f"  | {nat(d)} => some .{op}" for d, op in sorted(inputs.items())),
        "  | _ => none",
        "",
        "-- Fn::call declaration, closure type, and whether the item includes a shared reference.",
        "def workerImplementation : Nat → Option (Nat × Nat × Bool)",
        *(f"  | {nat(d)} => some ({nat(fn)},{nat(cl)},{flag(enum)})"
          for d, (fn, cl, enum) in sorted(rows.items())),
        "  | _ => none",
    ])


def result_op(c, declaration, inv, tag):
    """Read the Result declaration and both payload types, after ABI checks."""
    sig = declaration["signature"]
    name = path(declaration)
    require(name.startswith(dispatch.RESULT) and name == c.callee(inv), *tag, "Result target")
    op = name[len(dispatch.RESULT):]
    argc = 1 if op in ("branch", "from_residual") else 2
    require(len(inv["args"]) == len(sig["inputs"]) == argc and "Move" in inv["args"][0],
            *tag, "Result arguments")
    src = effects.adt(c, inv["args"][0]["Move"]["ty"])
    require(src == effects.adt(c, sig["inputs"][0]), *tag, "Result receiver")
    if op == "expect":
        return f".expect {nat(src)}"
    dst = effects.adt(c, sig["output"])
    require(dst == effects.adt(c, inv["dest"]["ty"]), *tag, "Result destination")
    if op == "branch":
        residual = c.types[dst]["kind"]["Enum"][1]["fields"][0]["ty"]
        return f".branch {nat(src)} {nat(dst)} {nat(effects.adt(c, residual))}"
    if op == "from_residual":
        _, err = dispatch.result_types(c, sig["inputs"][0], tag)
        _, new = dispatch.result_types(c, sig["output"], tag)
        convert = type_key(c, err) != type_key(c, new)
        return f".residual {nat(src)} {nat(dst)} {flag(convert)}"
    require(op in ("map", "map_err"), *tag, "Result operation")
    fn = sig["inputs"][1]
    if "FnDef" not in c.resolve(fn):
        require(c.types[effects.adt(c, fn)]["kind"] == {"Struct": []},
                *tag, "captured Result mapper")
    return f".{'mapErr' if op == 'map_err' else 'map'} {nat(src)} {nat(dst)}"


def results(c, modules, instances, calls):
    """Extract the Result plumbing by declaration number, including error conversions."""
    rows = {}
    private = {d["def_id"] for d in instances.values()}
    for group in modules.values():
        for f, *_ in group:
            for j, dest in calls[f.key].items():
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                name = c.callee(inv)
                if not name.startswith(dispatch.RESULT):
                    continue
                tag = f.key, j, name
                require(dest is not None and dest not in private and
                        inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": dest}},
                        *tag, "Result declaration")
                dispatch.plumbing(c, instances[f.key], j, name)
                op = result_op(c, c.functions[dest], inv, tag)
                require(rows.setdefault(dest, op) == op, *tag, "Result type mismatch")
    return module([], [
        "inductive ResultOp",
        "  | branch (src flow residual : Nat)",
        "  | residual (src dst : Nat) (convert : Bool)",
        "  | mapErr (src dst : Nat)",
        "  | map (src dst : Nat)",
        "  | expect (src : Nat)",
        "",
        "def resultImplementation : Nat → Option ResultOp",
        *(f"  | {nat(d)} => some ({op})" for d, op in sorted(rows.items())),
        "  | _ => none",
    ])


VEC = "alloc::vec::impl::"
VEC_OPS = {
    "deref": "deref", "deref_mut": "derefMut", "as_slice": "asSlice",
    "index": "index", "index_mut": "indexMut",
    "new": "new", "with_capacity": "withCapacity",
    "push": "push", "reserve": "reserve", "clear": "clear",
}


def vector_item(c, ty):
    require(c.ty_name(ty) == "alloc::vec::Vec", "vector type")
    decl = c.types[effects.adt(c, ty)]
    item, allocator = decl["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"]
    require(c.ty_name(allocator) == "alloc::alloc::Global", "vector allocator")
    return item


def vector_signature(c, sig, op):
    """Distinguish Vec<T>[usize] from range indexing and check the reference ABI."""
    require(sig["abi"] == "Rust" and sig["is_unsafe"] is False and sig["is_variadic"] is False,
            "vector ABI")
    ins, out = sig["inputs"], sig["output"]
    word = {"Literal": {"UInt": "Usize"}}
    if op in ("new", "with_capacity"):
        vector_item(c, out)
        require([c.resolve(t) for t in ins] == ([] if op == "new" else [word]),
                "vector constructor")
        return VEC_OPS[op]

    index = op in ("index", "index_mut")
    require(len(ins) == (2 if index or op in ("push", "reserve") else 1), "vector arity")
    ref = c.resolve(ins[0]).get("Ref")
    kind = "Shared" if op in ("deref", "as_slice", "index") else "Mut"
    require(ref and ref[2] == kind, "vector receiver")
    item = vector_item(c, ref[1])
    if op in ("push", "reserve", "clear"):
        dst = c.resolve(out).get("Adt")
        require(dst and dst["id"] == "Tuple" and dst["generics"]["types"] == [], "vector unit")
        if op == "push":
            require(type_key(c, ins[1]) == type_key(c, item), "vector element")
        if op == "reserve":
            require(c.resolve(ins[1]) == word, "vector reservation")
    else:
        dst = c.resolve(out).get("Ref")
        require(dst and dst[2] == kind and dst[0] == ref[0], "vector borrow")
        if index and c.resolve(ins[1]) != word:
            require(op == "index" and c.ty_name(ins[1]) in
                    ("core::ops::range::Range", "core::ops::range::RangeTo"), "vector index")
            return None
        element = dst[1] if index else c.resolve(dst[1]).get("Slice")
        require(element and type_key(c, element) == type_key(c, item), "vector element")
    return VEC_OPS[op]


def vector_op(c, decl, inv, tag):
    name = path(decl)
    require(name.startswith(VEC) and name == c.callee(inv), *tag, "vector target")
    sig = decl["signature"]
    op = vector_signature(c, sig, name[len(VEC):])
    require(len(inv["args"]) == len(sig["inputs"]), *tag, "vector arguments")
    for i, (arg, t) in enumerate(zip(inv["args"], sig["inputs"])):
        mode, value = single(arg)
        require((mode == "Move" or (i == 1 and op == "index" and mode == "Const")) and
                type_key(c, value["ty"]) == type_key(c, t), *tag, "vector operand", i)
    require(type_key(c, inv["dest"]["ty"]) == type_key(c, sig["output"]),
            *tag, "vector destination")
    return op


def vectors(c, modules, instances, calls):
    """Select only the local, direct Vec methods evaluated by the Rust stack."""
    rows = {}
    private = {d["def_id"] for d in instances.values()}
    for group in modules.values():
        for f, _, _, selected, *_ in group:
            for j, dest in calls[f.key].items():
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                name = c.callee(inv)
                if not name.startswith(VEC) or name[len(VEC):] not in VEC_OPS:
                    continue
                tag = f.key, j, name
                require(dest is not None and dest not in private and j not in selected and
                        inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": dest}},
                        *tag, "vector declaration")
                op = vector_op(c, c.functions[dest], inv, tag)
                require(rows.setdefault(dest, op) == op, *tag, "vector operation")
    return module([], [
        "inductive VecOp",
        "  | deref | derefMut | asSlice | index | indexMut",
        "  | new | withCapacity | push | reserve | clear",
        "  deriving DecidableEq",
        "",
        "def vectorImplementation : Nat → Option VecOp",
        *(f"  | {nat(d)} => some .{op}" for d, op in sorted(rows.items()) if op is not None),
        "  | _ => none",
    ])


HASH_FAMILIES = {
    effects.HASH + "Shake256Hash": ("shake", "digest::core_api::wrapper::CoreWrapper"),
    effects.HASH + "Blake3Hash": ("blake", "blake3::Hasher"),
}
HASH_OPERATIONS = {
    effects.HASH + "Hash::new": ("new", 0),
    effects.HASH + "impl::update_hash_value": ("update", 2),
    effects.HASH + "impl::output_reset": ("reset", 1),
}


def hash_signature(c, sig, name, digest_id=5):
    """Resolve identically printed SHAKE and BLAKE3 methods by their concrete state type."""
    require(sig["abi"] == "Rust" and sig["is_unsafe"] is False and sig["is_variadic"] is False,
            "hasher ABI")
    op, arity = HASH_OPERATIONS[name]
    ins, out = sig["inputs"], sig["output"]
    require(len(ins) == arity, "hasher arity")
    if not ins:
        state = out
    else:
        ref = c.resolve(ins[0]).get("Ref")
        require(ref and ref[2] == "Mut", "hasher receiver")
        state = ref[1]
    outer = effects.adt(c, state)
    declaration = c.types[outer]
    info = HASH_FAMILIES.get(path(declaration))
    require(info, "hasher family")
    family, wrapper = info
    fields = declaration["kind"]["Struct"]
    require([f["name"] for f in fields] == ["inner"], "hasher layout")
    inner = effects.adt(c, fields[0]["ty"])
    require(path(c.types[inner]) == wrapper and c.types[inner]["kind"] == "Opaque",
            "hasher engine")
    if family == "shake":
        core, = c.types[inner]["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"]
        require(c.ty_name(core) == "sha3::Shake256Core", "SHAKE256 core")
    byte = {"Literal": {"UInt": "U8"}}
    if op == "update":
        ref = c.resolve(ins[1]).get("Ref")
        require(ref and ref[2] == "Shared" and "Slice" in c.resolve(ref[1]) and
                c.resolve(c.resolve(ref[1])["Slice"]) == byte, "hasher input bytes")
        unit = c.resolve(out).get("Adt")
        require(unit and unit["id"] == "Tuple" and unit["generics"]["types"] == [],
                "hasher update output")
    if op == "reset":
        digest = effects.adt(c, out)
        require(digest == digest_id and path(c.types[digest]) == effects.HASH + "Digest512",
                "hasher output type")
        fields = c.types[digest]["kind"]["Struct"]
        require(len(fields) == 1 and fields[0]["name"] is None, "digest fields")
        item, size = c.resolve(fields[0]["ty"])["Array"]
        require(c.resolve(item) == byte and natural(size) == "64" and
                c.resolve(size["ty"]) == {"Literal": {"UInt": "Usize"}}, "digest byte layout")
    return family, op, outer, inner


def hash_operation(c, decl, inv, tag, digest_id=5):
    name = path(decl)
    require(name in effects.HASH_OPS and name == c.callee(inv), *tag, "hash target")
    sig = decl["signature"]
    result = hash_signature(c, sig, name, digest_id)
    require(len(inv["args"]) == len(sig["inputs"]) and
            all("Move" in a and type_key(c, a["Move"]["ty"]) == type_key(c, t)
                for a, t in zip(inv["args"], sig["inputs"])), *tag, "hasher operands")
    require(type_key(c, inv["dest"]["ty"]) == type_key(c, sig["output"]),
            *tag, "hasher destination")
    return result


def hashes(c, modules, instances, calls, *, digest_id=5):
    """Keep the concrete owner and private engine separate in the heap model."""
    rows, layouts = {}, {}
    private = {d["def_id"] for d in instances.values()}
    for group in modules.values():
        for f, _, _, selected, *_ in group:
            for j, dest in calls[f.key].items():
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                name = c.callee(inv)
                if name not in effects.HASH_OPS:
                    continue
                tag = f.key, j, name
                require(dest is not None and dest not in private and j in selected and
                        inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": dest}},
                        *tag, "hash declaration")
                family, op, outer, inner = hash_operation(c, c.functions[dest], inv, tag, digest_id)
                require(layouts.setdefault(family, (outer, inner)) == (outer, inner) and
                        rows.setdefault(dest, (family, op)) == (family, op), *tag, "hasher identity")
    require(set(rows.values()) == {(f, op) for f, _ in HASH_FAMILIES.values()
                                  for op, _ in HASH_OPERATIONS.values()}, "missing hash method")
    return module([], [
        "inductive HashFamily",
        "  | shake | blake",
        "  deriving DecidableEq",
        "",
        "inductive HashOp",
        "  | new | update | reset",
        "  deriving DecidableEq",
        "",
        "def hashLayout : HashFamily → Nat × Nat",
        *(f"  | .{f} => ({nat(outer)},{nat(inner)})"
          for f, (outer, inner) in sorted(layouts.items())),
        "",
        "def hashImplementation : Nat → Option (HashFamily × HashOp)",
        *(f"  | {nat(d)} => some (.{f},.{op})" for d, (f, op) in sorted(rows.items())),
        "  | _ => none",
    ])


# These types are the ones marshalled by Stacktables. Region names can
# vary between a declaration and a call, but the mutability must agree.
TABLE_DIGEST = effects.HASH + "Digest512"
TABLE_FIELD = "algebra::goldilocks::Goldilocks"
TABLE_PROOF = f"pcs::utils::merkle_tree::MerkleMultiProof<{TABLE_DIGEST}>"
TABLE_DATA = f"pcs::whir::RoundTables<{TABLE_FIELD},{TABLE_DIGEST}>"
TABLE_ERROR = "pcs::whir::Error"


def table_vec(item):
    return f"alloc::vec::Vec<{item},alloc::alloc::Global>"


TABLE_FLAT = table_vec(TABLE_FIELD)
TABLE_COLUMNS = f"&[{table_vec(TABLE_FLAT)}]"
TABLE_FIELDS = [
    ("extension_context", "&" + TABLE_DIGEST),
    ("context", "&" + TABLE_DIGEST),
    ("groups", f"&[({TABLE_DIGEST},{table_vec('usize')})]"),
    ("columns", TABLE_COLUMNS),
    ("paths", f"&[{TABLE_PROOF}]"),
    ("heights", "&[usize]"),
    ("lifted", "bool"),
]
TABLE_HELPERS = {
    "pcs::whir::check_table_counts": (3338, 2, [TABLE_COLUMNS, "bool", "&[usize]", "usize"], 145),
    "pcs::whir::join_table_blocks": (3339, 25, [
        TABLE_COLUMNS, "&[usize]", "bool", "&[usize]", "usize", "usize", TABLE_FLAT], 1159),
}


def table_signature(c, sig, inputs, output):
    require(sig["abi"] == "Rust" and sig["is_unsafe"] is False and sig["is_variadic"] is False,
            "table ABI")
    require([rust_type(c, t) for t in sig["inputs"]] == inputs, "table arguments")
    if output == "bool":
        require(rust_type(c, sig["output"]) == output, "path result")
        return
    require(effects.adt(c, sig["output"]) == output, "table destination")
    if output == 5:
        require(rust_type(c, sig["output"]) == TABLE_DIGEST, "table digest")
        return
    item, error = dispatch.result_types(c, sig["output"], ("table result", output))
    require(rust_type(c, error) == TABLE_ERROR and effects.adt(c, error) == 146, "table error")
    payload = {145: "()", 1159: TABLE_FLAT, 326: table_vec(TABLE_DIGEST)}
    require(rust_type(c, item) == payload[output], "table payload", output)


def table_fields(c, i, expected):
    fields = c.types[i]["kind"]["Struct"]
    require([(f["name"], rust_type(c, f["ty"])) for f in fields] == expected,
            "table layout", i)


def table_helpers(c, modules, instances, calls):
    """Check the layout and call sites attached to the extracted table routines."""
    group = ["&" + TABLE_DATA, "&[usize]", "usize", "usize"]
    signatures = {
        "tablePaths": (group, 145),
        "tableWorker": (group + ["usize"], 145),
        "tableLeaves": (["&" + TABLE_DIGEST, TABLE_COLUMNS, "&[usize]", "bool",
                         "&[usize]", "usize", "&[usize]"], 326),
        "tableBlock": (["bool", "&" + TABLE_DIGEST, "usize", "usize", f"&[{TABLE_FIELD}]"], 5),
        "multiPath": (["&" + TABLE_DIGEST, "usize", "&[usize]", f"&[{TABLE_DIGEST}]",
                       "&" + TABLE_PROOF], "bool"),
    }
    for key, types in signatures.items():
        sig = instances[key]["signature"]
        table_signature(c, sig, *types)
        if key in ("tablePaths", "tableWorker", "multiPath"):
            t = sig["inputs"][-1 if key == "multiPath" else 0]
            require(effects.adt(c, c.resolve(t)["Ref"][1]) == (92 if key == "multiPath" else 1108),
                    "table reference", key)
    table_fields(c, 1108, TABLE_FIELDS)
    table_fields(c, 92, [("aux_hashes", table_vec(TABLE_DIGEST))])
    table_fields(c, 146, [(None, "&str")])
    private = {d["def_id"] for d in instances.values()}
    seen = set()
    for group in modules.values():
        for f, _, _, selected, *_ in group:
            for j, dest in calls[f.key].items():
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                name = c.callee(inv)
                if name not in TABLE_HELPERS:
                    continue
                d, block, inputs, output = TABLE_HELPERS[name]
                tag = f.key, j, name
                require(f.key == "tableLeaves" and j == block and j not in selected and
                        d == dest and d not in private and path(c.functions[d]) == name and
                        inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": d}},
                        *tag, "table declaration")
                sig = c.functions[d]["signature"]
                table_signature(c, sig, inputs, output)
                require(len(inv["args"]) == len(inputs) and
                        all("Move" in a and type_key(c, a["Move"]["ty"]) == type_key(c, t)
                            for a, t in zip(inv["args"], sig["inputs"])), *tag, "table operands")
                require(type_key(c, inv["dest"]["ty"]) == type_key(c, sig["output"]),
                        *tag, "table return")
                seen.add(name)
    require(seen == set(TABLE_HELPERS), "missing table helper")


SLICE_TESTS = {"core::slice::impl::len": {"UInt": "Usize"},
               "core::slice::impl::is_empty": "Bool"}


def slice_signature(c, sig, name):
    require(sig["abi"] == "Rust" and sig["is_unsafe"] is False and sig["is_variadic"] is False,
            "slice ABI")
    require(len(sig["inputs"]) == 1, "slice arity")
    ref = c.resolve(sig["inputs"][0]).get("Ref")
    require(ref and ref[2] == "Shared" and "Slice" in c.resolve(ref[1]), "shared slice")
    require(c.resolve(sig["output"]) == {"Literal": SLICE_TESTS[name]}, "slice result")


def slice_tests(c, modules, instances, calls):
    """Pin shared borrows for the built-in len and the local is_empty service."""
    private = {d["def_id"] for d in instances.values()}
    seen = set()
    for group in modules.values():
        for f, _, _, selected, *_ in group:
            for j, dest in calls[f.key].items():
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                name = c.callee(inv)
                if name not in SLICE_TESTS:
                    continue
                tag = f.key, j, name
                require(dest is not None and dest not in private and path(c.functions[dest]) == name and
                        inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": dest}},
                        *tag, "slice declaration")
                if name == "core::slice::impl::is_empty":
                    require(j not in selected, *tag, "slice test hook")
                sig = c.functions[dest]["signature"]
                slice_signature(c, sig, name)
                args = inv["args"]
                require(len(args) == 1 and "Move" in args[0] and
                        type_key(c, args[0]["Move"]["ty"]) == type_key(c, sig["inputs"][0]),
                        *tag, "slice argument")
                require(type_key(c, inv["dest"]["ty"]) == type_key(c, sig["output"]),
                        *tag, "slice return")
                seen.add(name)
    require(seen == set(SLICE_TESTS), "missing slice method")


# The seven monomorphizations of hash_value_fixed share their control
# flow but not the Serde instance for the borrowed value.
FIXED_EXT = f"algebra::extension::binomial_extension::BinomialExtensionField<{TABLE_FIELD},6>"
FIXED_PAIR = f"{TABLE_FIELD},{FIXED_EXT}"
FIXED_ROOT = f"&[u8],&{TABLE_DIGEST},&{TABLE_DIGEST}"
FIXED_HEADER = f"&[u8;4],&{TABLE_DIGEST}"
FIXED_VALUES = {
    "liftDigest": (2932, 2933,
                   f"&(&[u8;29],alloc::string::String,usize,&pcs::whir::LiftParameters<{FIXED_PAIR}>)"),
    "helper97": (2939, 2940, f"&({FIXED_HEADER},u64,&[{TABLE_FIELD}])"),
    "helper106": (3099, 3100, f"&({FIXED_ROOT},u32,u32)"),
    "extensionFixed": (3109, 3110, f"&({FIXED_HEADER},u32,u64,&[{FIXED_EXT}])"),
    "helper112": (3219, 3220, f"&({FIXED_HEADER},u64,{TABLE_FLAT})"),
    "helper116": (3330, 3331, f"&({FIXED_HEADER},u32,u64,&[{TABLE_FIELD}])"),
    "helper117": (3336, 3337, f"&({FIXED_ROOT})"),
}


def bincode_config(mode):
    return (f"bincode::config::Configuration<bincode::config::LittleEndian,"
            f"bincode::config::{mode},bincode::config::NoLimit>")


def fixed_calls(key):
    put, own, value = FIXED_VALUES[key]
    standard, fixed = bincode_config("Varint"), bincode_config("Fixint")
    error = "bincode::error::EncodeError"
    serde = "bincode::features::serde::ser"
    return {
        2: (53, "bincode::config::standard", [], standard, 123),
        4: (2931, "bincode::config::impl::with_fixed_int_encoding", [standard], fixed, 1289),
        7: (put, serde + "::encode_into_slice", [value, "&mut [u8]", fixed],
            f"core::result::Result<usize,{error}>", 1270),
        9: (2838, "core::array::impl::index", ["&[u8;2048]", "core::ops::range::RangeTo<usize>"],
            "&[u8]", None),
        13: (own, serde + "::encode_to_vec", [value, fixed],
             f"core::result::Result<{table_vec('u8')},{error}>", 121),
    }


def fixed_signature(c, sig, inputs, output, decl):
    require(sig["abi"] == "Rust" and sig["is_unsafe"] is False and sig["is_variadic"] is False,
            "fixed serializer ABI")
    require([rust_type(c, t) for t in sig["inputs"]] == inputs, "fixed serializer arguments")
    require(rust_type(c, sig["output"]) == output, "fixed serializer return")
    if decl is not None:
        require(effects.adt(c, sig["output"]) == decl, "fixed serializer destination")


def fixed_serializers(c, modules, instances, calls):
    """Validate both encoding paths and the exact integer and byte-array layout."""
    table_fields(c, 616, [("end", "usize")])
    table_fields(c, 68, [("total_vars", "usize"), ("lift_vars", "usize"), ("num_rows", "usize"),
                         ("inner", f"pcs::whir::Parameters<{FIXED_PAIR}>"), ("zk_tail_len", "usize")])
    table_fields(c, 67, [("num_vars", "usize"), ("blowup", "usize"),
                         *((name, table_vec("usize")) for name in ("folding_factors", "domain_shifts",
                                                                   "queries")),
                         ("final_vars", "usize"), ("domain_root", TABLE_FIELD),
                         ("pow_bits", "usize"), ("beep_samples", "usize"),
                         ("_ext", f"core::marker::PhantomData<{FIXED_EXT}>")])
    err = c.types[122]["kind"]["Enum"][0]
    require(path(c.types[122]) == "bincode::error::EncodeError" and
            err["name"] == "UnexpectedEnd" and not err["fields"], "failed stack write")
    private = {d["def_id"] for d in instances.values()}
    seen = set()
    for group in modules.values():
        for f, _, _, selected, *_ in group:
            if f.key not in FIXED_VALUES:
                continue
            seen.add(f.key)
            fixed_signature(c, instances[f.key]["signature"], [FIXED_VALUES[f.key][2]], TABLE_DIGEST, 5)
            for j, (d, name, inputs, output, decl) in fixed_calls(f.key).items():
                tag = f.key, j, name
                inv = f.blocks[j]["terminator"]["kind"]["Call"]["call"]
                require(j not in selected and calls[f.key].get(j) == d and d not in private and
                        path(c.functions[d]) == c.callee(inv) == name and
                        inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": d}},
                        *tag, "fixed serializer declaration")
                sig = c.functions[d]["signature"]
                fixed_signature(c, sig, inputs, output, decl)
                require(len(inv["args"]) == len(inputs) and
                        all("Move" in a and type_key(c, a["Move"]["ty"]) == type_key(c, t)
                            for a, t in zip(inv["args"], sig["inputs"])), *tag, "serializer operands")
                require(type_key(c, inv["dest"]["ty"]) == type_key(c, sig["output"]),
                        *tag, "serializer output")
                if j in (7, 13):
                    item, error = dispatch.result_types(c, sig["output"], tag)
                    require(effects.adt(c, error) == 122 and
                            rust_type(c, item) == ("usize" if j == 7 else table_vec("u8")),
                            *tag, "serializer result")
                if j == 9:
                    require(effects.adt(c, sig["inputs"][1]) == 616, *tag, "range type")
    require(seen == set(FIXED_VALUES), "missing fixed serializer")


# The two local Digest512 adapters are part of the ULLBC proof. Their
# array operations and the u32 conversion use standard library semantics.
DIGEST_REF = "&" + TABLE_DIGEST
DIGEST_ARRAY = "&[u8;64]"
DIGEST_HELPERS = {
    2937: ("core::num::impl::to_le_bytes", ["u32"], "[u8;4]"),
    1486: (effects.HASH + "impl::as_ref", [DIGEST_REF], "&[u8]"),
    1795: (effects.HASH + "impl::eq", [DIGEST_REF, DIGEST_REF], "bool"),
    2116: ("core::array::equality::impl::eq", [DIGEST_ARRAY, DIGEST_ARRAY], "bool"),
}


def digest_call(c, inv, d):
    name, inputs, output = DIGEST_HELPERS[d]
    fun = c.functions[d]
    require(path(fun) == c.callee(inv) == name and fun["def_id"] == d and
            inv["func"]["Regular"]["kind"] == {"Fun": {"Regular": d}},
            "digest helper target", d)
    sig = fun["signature"]
    require(sig["abi"] == "Rust" and sig["is_unsafe"] is False and sig["is_variadic"] is False,
            "digest helper ABI", d)
    require([rust_type(c, t) for t in sig["inputs"]] == inputs and
            rust_type(c, sig["output"]) == output, "digest helper signature", d)
    require(len(inv["args"]) == len(inputs) and
            all("Move" in a and type_key(c, a["Move"]["ty"]) == type_key(c, t)
                for a, t in zip(inv["args"], sig["inputs"])) and
            type_key(c, inv["dest"]["ty"]) == type_key(c, sig["output"]),
            "digest helper operands", d)


def digest_adapter(c, d, key, temporaries):
    fun = c.functions[d]
    name, inputs, output = DIGEST_HELPERS[d]
    code = fun["body"]["Unstructured"]
    slots = code["locals"]
    require(slots["arg_count"] == len(inputs) and
            [rust_type(c, v["ty"]) for v in slots["locals"]] == [output, *inputs, *temporaries],
            "digest adapter layout", d)
    return Function(key, name, code["body"], slots["locals"], "", len(inputs))


def digest_helpers(c, modules, instances, calls):
    """Include both Digest512 adapter bodies and check their exact call sites."""
    table_fields(c, 5, [(None, "[u8;64]")])
    node = instances["internalNode"]
    require(node["def_id"] == 2677 and path(node) == effects.HASH + "Hash::hash_internal_node",
            "internal node declaration")
    table_signature(c, node["signature"], ["u8", "u32", DIGEST_REF, DIGEST_REF], 5)
    sites = {"internalNode": [(2, 2937), (11, 1486), (13, 1486)], "multiPath": [(87, 1795)]}
    private = {d["def_id"] for d in instances.values()}
    require(not private.intersection(DIGEST_HELPERS), "private digest helper")
    seen = set()
    for group in modules.values():
        for f, _, _, selected, *_ in group:
            if f.key not in sites:
                continue
            seen.add(f.key)
            for j, d in sites[f.key]:
                require(j not in selected and calls[f.key].get(j) == d, "digest site", f.key, j)
                digest_call(c, f.blocks[j]["terminator"]["kind"]["Call"]["call"], d)
    require(seen == sites.keys(), "missing digest helper site")

    view = digest_adapter(c, 1486, "digestView", [DIGEST_ARRAY, DIGEST_ARRAY])
    eq = digest_adapter(c, 1795, "digestEqual", [DIGEST_ARRAY, DIGEST_ARRAY])
    digest_call(c, eq.blocks[0]["terminator"]["kind"]["Call"]["call"], 2116)
    dst, op = view.blocks[0]["statements"][5]["kind"]["Assign"]
    cast_spec, arg = op["UnaryOp"]
    unsize(c, cast_spec["Cast"]["Unsize"], arg["Move"]["ty"], dst["ty"])
    return module([], [
        f"def {f.key} : Body :=\n  {body(c, f, c.functions[d])}"
        for d, f in [(1486, view), (1795, eq)]
    ])
