"""Resolve external calls by monomorphized declaration and check their Rust types.

The call operand types include caller regions. Compare them to the signature
modulo regions only. Stable names and source digests identify declarations
in the generated table without depending on Charon's local numbering.
"""
from dataclasses import dataclass
import hashlib
import json

from .project import local, path, require
from .return_types import payload


def type_key(c, ty):
    """Keep local definition IDs here. Two identically printed types may differ."""
    def erase(v):
        if isinstance(v, list):
            return tuple(erase(x) for x in v)
        if not isinstance(v, dict):
            return v
        if "Deduplicated" in v or "HashConsedValue" in v:
            return erase(c.resolve(v))
        if "Ref" in v:
            require(len(v) == 1 and len(v["Ref"]) == 3, "invalid reference")
            return "Ref", erase(v["Ref"][1]), v["Ref"][2]
        return tuple((k, len(value) if k == "regions" else erase(value))
                     for k, value in sorted(v.items()))
    return erase(ty)


def length(c, x):
    require(c.resolve(x["ty"]) == {"Literal": {"UInt": "Usize"}}, "array length", x)
    kind, n = x["kind"]["Literal"]["Scalar"]["Unsigned"]
    require(kind == "Usize" and n.isdecimal(), x)
    return n


def constant(c, x):
    kind = c.resolve(x["ty"])
    if kind in ({"Literal": {"UInt": "U32"}}, {"Literal": {"Int": "I32"}}):
        signed = "Int" in kind["Literal"]
        ty = "I32" if signed else "U32"
        tag, n = x["kind"]["Literal"]["Scalar"]["Signed" if signed else "Unsigned"]
        require(ty == tag and n.isdecimal() and int(n) < 2 ** (31 if signed else 32),
                "constant argument", x)
        return n + ty.lower()
    return length(c, x)


def generics(c, args):
    require(not args["trait_refs"], "unresolved trait reference")
    return (tuple(rust_type(c, t) for t in args["types"]) +
            tuple(constant(c, n) for n in args["const_generics"]))


def parameters(c, d):
    last = d["item_meta"]["name"][-1]
    if "Instantiated" in last:
        return generics(c, last["Instantiated"]["skip_binder"])
    return ()


def item_name(c, d):
    args = parameters(c, d)
    return path(d) + ("<" + ",".join(args) + ">" if args else "")


def rust_type(c, ty):
    """Print the supported concrete type fragment, omitting region names."""
    node = c.resolve(ty)
    require(len(node) == 1, "type", node)
    kind, x = next(iter(node.items()))
    if kind == "Literal":
        if x == "Bool":
            return "bool"
        if x == {"Int": "I64"}:
            return "i64"
        require(isinstance(x, dict) and set(x) == {"UInt"}, "literal type", x)
        return x["UInt"].lower()
    if kind == "RawPtr":
        t, mode = x
        require(mode in ("Shared", "Mut"), "pointer mode", mode)
        return ("*mut " if mode == "Mut" else "*const ") + rust_type(c, t)
    if kind == "Ref":
        _, t, mode = x
        require(mode in ("Shared", "Mut"), "reference mode", mode)
        return ("&mut " if mode == "Mut" else "&") + rust_type(c, t)
    if kind == "Slice":
        return "[" + rust_type(c, x) + "]"
    if kind == "Array":
        return "[" + rust_type(c, x[0]) + ";" + length(c, x[1]) + "]"
    if kind == "FnDef":
        fn = x["skip_binder"]
        require(not generics(c, fn["generics"]), "function argument", fn)
        return "fn " + item_name(c, c.functions[fn["kind"]["Fun"]["Regular"]])
    require(kind == "Adt", "unsupported external type", kind)
    args = generics(c, x["generics"])
    if x["id"] == "Tuple":
        return "(" + ",".join(args) + ("," if len(args) == 1 else "") + ")"
    require(not args, "expected monomorphized type", x["id"])
    if x["id"] == {"Builtin": "Str"}:
        return "str"
    return item_name(c, c.types[x["id"]["Adt"]])


@dataclass(frozen=True)
class Declaration:
    symbol: str
    definition: str
    inputs: tuple
    output: str
    kind: str
    unit: bool
    digest: str | None


def declaration(c, rust, source, d, symbol, *, unsafe=False):
    name = path(d)
    require(symbol == name or (symbol.startswith(name + "<") and symbol.endswith(">")),
            "external target", name, symbol)
    sig = d["signature"]
    require(sig["is_unsafe"] == unsafe and sig["abi"] == "Rust" and not sig["is_variadic"],
            "unsupported external calling convention", symbol)
    output = sig["output"]
    result, unit, _ = payload(c, symbol, output)
    shape = "result" if result else "boolean" if c.resolve(output) == {"Literal": "Bool"} else "value"
    digest = None
    if "Unstructured" in d["body"]:
        slot = d["body"]["Unstructured"]["locals"]["locals"][0]
        require(slot["index"] == 0 and type_key(c, slot["ty"]) == type_key(c, output),
                symbol, "wrong return place type")
        digest = hashlib.sha256(source(c, d, rust).encode()).hexdigest()
    else:
        require(d["body"] == "Opaque", "unexpected declaration", symbol)
    return Declaration(symbol, item_name(c, d), tuple(rust_type(c, t) for t in sig["inputs"]),
                       rust_type(c, output), shape, unit, digest)


def check_call(c, f, block, action, projected, d, desc):
    call = f.blocks[block]["terminator"]["kind"]["Call"]["call"]
    tag = (f.key, block, desc.symbol)
    require(call["func"]["Regular"]["kind"]["Fun"]["Regular"] == d["def_id"],
            *tag, "callee ID mismatch")
    check_operands(c, f, block, action, projected, d, desc)


def check_operands(c, f, block, action, projected, d, desc):
    """Check operand and result types after resolving the callee."""
    sig = d["signature"]
    call = f.blocks[block]["terminator"]["kind"]["Call"]["call"]
    tag = (f.key, block, desc.symbol)
    require(len(call["args"]) == len(sig["inputs"]) == len(projected),
            *tag, "argument count")
    for j, (operand, expected) in enumerate(zip(call["args"], sig["inputs"])):
        require(len(operand) == 1 and next(iter(operand)) in ("Move", "Copy", "Const"),
                *tag, "operand kind", j)
        place = next(iter(operand.values()))
        actual = place["ty"]
        require(type_key(c, actual) == type_key(c, expected), *tag, "argument type", j)
        if "Const" not in operand and (slot := local(place)) is not None:
            require(type_key(c, f.locals[slot]["ty"]) == type_key(c, actual),
                    *tag, "argument local", j)
    require(type_key(c, call["dest"]["ty"]) == type_key(c, sig["output"]),
            *tag, "destination type")
    dest = local(call["dest"])
    require(dest is not None and type_key(c, f.locals[dest]["ty"]) == type_key(c, sig["output"]),
            *tag, "destination local")
    allowed = {"result": ("call",), "boolean": ("predicate", "call", "visit"), "value": ("visit",)}
    require(action in allowed[desc.kind], *tag, "incompatible call mode", desc.kind, action)


def inventory(c, rust, modules, source):
    parts = [part for group in modules.values() for part in group]
    bodies = {f.full_name for f, *_ in parts}
    defs, sites = {}, {}
    for f, _, _, selected, _, args, _ in parts:
        entries = {}
        for b, (action, label, name, _) in sorted(selected.items()):
            if name in bodies:
                continue
            if name.startswith("mir::"):
                require(b >= 0, f.key, name, "invalid synthetic call")
                term = f.blocks[b]["terminator"]["kind"]
                require((name == "mir::return" and term == "Return") or
                        (name in ("mir::dimension", "mir::version", "mir::empty_trailer")
                         and "Switch" in term), f.key, name, "invalid MIR marker")
                continue
            require(b >= 0, f.key, b, "external worker")
            call = f.blocks[b]["terminator"]["kind"]["Call"]["call"]
            ident = call["func"]["Regular"]["kind"]["Fun"]["Regular"]
            d = c.functions[ident]
            if ident not in defs:
                defs[ident] = declaration(c, rust, source, d, name)
            desc = defs[ident]
            require(desc.symbol == name, f.key, b, "ambiguous external symbol")
            check_call(c, f, b, action, args[b][0], d, desc)
            entries[b] = (label, desc)
        sites[f.key] = entries
    require(len(set(defs.values())) == len(defs), "indistinguishable external instances")
    return sites


def generate(sites, parts, *, calls=None):
    """Use dense indices local to this inventory, independent of Charon IDs."""
    out = [
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks",
        "", "@[expose] public section",
        "-- Generated from monomorphized declarations by scripts/check-hayate-source.py.",
        "namespace FormalProof4FHE.HasteBoots.HayateRustSource.External", "",
        "inductive Kind", "  | value", "  | boolean", "  | result",
        "  deriving DecidableEq", "",
        "/-- Rust types omit lifetime names. The optional digest identifies the",
        "    source of an available function body for review. -/",
        "structure Declaration where",
        "  symbol : String",
        "  definition : String",
        "  inputs : List String",
        "  output : String",
        "  kind : Kind",
        "  unit : Bool",
        "  digest : Option String", "",
        "structure Link where",
        "  letter : Nat",
        *(["  functionId : Nat"] if calls is not None else []),
        "  decl : Declaration", "",
    ]
    ids = {}
    routes = ["def atBlock : Nat → Nat → Option Link"]
    for i, (f, *_) in enumerate(parts):
        entries = sites[f.key]
        if not entries:
            continue
        routes.append(f"  | {i} => fun -- {f.key}")
        for b, (label, d) in entries.items():
            if d not in ids:
                ids[d] = len(ids)
                digest = "none" if d.digest is None else "some " + json.dumps(d.digest)
                out += [
                    f"def decl{ids[d]} : Declaration :=",
                    f"  ⟨{json.dumps(d.symbol)},",
                    f"   {json.dumps(d.definition)},",
                    f"   {json.dumps(d.inputs)},",
                    f"   {json.dumps(d.output)},",
                    f"   .{d.kind},{str(d.unit).lower()},{digest}⟩", "",
                ]
            number = ""
            if calls is not None:
                target = calls[f.key][b]
                require(type(target) is int and target >= 0, f.key, b, "foreign declaration")
                number = f"{target},"
            routes.append(f"    | {b} => some ⟨{label},{number}decl{ids[d]}⟩")
        routes.append("    | _ => none")
    routes += ["  | _ => fun _ => none", "",
               "end FormalProof4FHE.HasteBoots.HayateRustSource.External", ""]
    return "\n".join(out + routes)
