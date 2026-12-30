"""Resolve and type-check calls, including ones erased by the projection."""
from . import effects
from .foreign import type_key
from .project import local, path, reachable, require, variable
from .return_types import payload

ENCODER = "algebra::goldilocks::impl::FIXED_LE_BYTES"
RESULT = "core::result::impl::"
INFALLIBLE = "core::convert::Infallible"


def check_signature(c, tag, sig, actual, out):
    require(sig["abi"] == "Rust" and not sig["is_variadic"], *tag, "calling convention")
    require(len(actual) == len(sig["inputs"]), *tag, "argument count")
    for i, (ty, expected) in enumerate(zip(actual, sig["inputs"])):
        require(type_key(c, ty) == type_key(c, expected), *tag, "argument type", i)
    require(type_key(c, out) == type_key(c, sig["output"]), *tag, "destination type")


def place_type(c, slots, value, tag):
    i = local(value)
    if i is not None:
        require(slots[i]["index"] == i and type_key(c, value["ty"]) == type_key(c, slots[i]["ty"]),
                *tag, "local type", i)
    return value["ty"]


def builtin(c, call, inputs, tag):
    """The builtin Fn adapter applies a function item to a tuple."""
    require(c.callee(call) == "core::ops::function::Fn::call" and len(inputs) == 2,
            *tag, "unknown dispatch")
    ref, _ = call["func"]["Regular"]["kind"]["Trait"]
    trait = c.resolve(ref)
    require(trait["kind"]["BuiltinOrAuto"]["builtin_data"] == "Fn", *tag, "function adapter")
    _, fn, mode = c.resolve(inputs[0])["Ref"]
    receiver, pair = trait["trait_decl_ref"]["skip_binder"]["generics"]["types"]
    require(mode == "Shared" and type_key(c, fn) == type_key(c, receiver),
            *tag, "Fn receiver")
    item = c.resolve(fn)["FnDef"]["skip_binder"]["kind"]["Fun"]["Regular"]
    args = c.resolve(inputs[1])["Adt"]
    require(args["id"] == "Tuple" and type_key(c, inputs[1]) == type_key(c, pair),
            *tag, "Fn arguments")
    return item, args["generics"]["types"]


def encoder(c, decl, b, call, inputs, tag):
    effects.le_bytes(c, decl, b)
    ty = call["func"]["Dynamic"]["Move"]
    slots = decl["body"]["Unstructured"]["locals"]["locals"]
    ptr = c.resolve(place_type(c, slots, ty, tag))["FnPtr"]["skip_binder"]
    require(len(inputs) == 1 and not ptr["is_unsafe"], *tag, "encoder signature")
    check_signature(c, tag, ptr, inputs, call["dest"]["ty"])
    for t, name in ((inputs[0], "algebra::goldilocks::Goldilocks"),
                    (ptr["output"], "u8")):
        _, inner, mode = c.resolve(t)["Ref"]
        elem = c.resolve(inner)["Slice"]
        require(mode == "Shared" and (c.resolve(elem) == {"Literal": {"UInt": "U8"}}
                 if name == "u8" else c.ty_name(elem) == name), *tag, "encoder type", name)


def resolve(c, impls, decl, b):
    """Return the declaration ID. The one dynamic encoder has a checked global."""
    body = decl["body"]["Unstructured"]
    call = body["body"][b]["terminator"]["kind"]["Call"]["call"]
    tag = path(decl), b, c.callee(call)
    slots = body["locals"]["locals"]
    out = place_type(c, slots, call["dest"], tag)
    inputs = []
    for arg in call["args"]:
        require(len(arg) == 1 and next(iter(arg)) in ("Const", "Move", "Copy"),
                *tag, "invalid argument")
        raw, = arg.values()
        inputs.append(raw["ty"] if "Const" in arg else place_type(c, slots, raw, tag))
    if "Dynamic" in call["func"]:
        encoder(c, decl, b, call, inputs, tag)
        return None
    j = effects.destination(c, impls, call)
    if j is None:
        j, inputs = builtin(c, call, inputs, tag)
    target = c.functions[j]
    require(target["def_id"] == j, *tag, "declaration index")
    sig = target["signature"]
    forward = path(decl).endswith("::impl::drop_glue") and path(target) == "core::ptr::drop_glue"
    require(not sig["is_unsafe"] or forward or path(target) == "core::fmt::impl::new",
            *tag, "unsafe call")
    check_signature(c, tag, sig, inputs, out)
    return j


def cleanup(c, decl, b):
    """Resolve precise destruction against the type of the dropped place."""
    body = decl["body"]["Unstructured"]
    drop = body["body"][b]["terminator"]["kind"]["Drop"]
    tag = path(decl), b
    require(drop["kind"] == "Precise", *tag, "imprecise drop")
    ty = place_type(c, body["locals"]["locals"], drop["place"], tag)
    ident = drop["fn_ptr"]["kind"]["Fun"]["Regular"]
    d = c.functions[ident]
    require(d["def_id"] == ident and path(d).endswith("::impl::drop_glue"),
            *tag, "cleanup target")
    origin = d["src"]["TraitImpl"]
    trait = origin["trait_ref"]
    impl = c.mod["trait_impls"][origin["impl_ref"]["id"]]["impl_trait"]
    require(origin["item_id"] == {"Method": 0} and not origin["reuses_default"] and
            path(c.mod["trait_decls"][trait["id"]]) == "core::marker::Destruct" and
            type_key(c, trait) == type_key(c, impl), *tag, "destructor implementation")
    self_ty, = trait["generics"]["types"]
    sig = d["signature"]
    receiver, = sig["inputs"]
    _, item, mode = c.resolve(receiver)["Ref"]
    result, unit, _ = payload(c, tag, sig["output"])
    require(mode == "Mut" and type_key(c, ty) == type_key(c, self_ty) == type_key(c, item),
            *tag, "cleanup receiver")
    require(sig["is_unsafe"] and sig["abi"] == "Rust" and not sig["is_variadic"] and
            not result and unit, *tag, "cleanup signature")
    return ident


def result_types(c, ty, tag):
    result, _, _ = payload(c, tag, ty)
    require(result, *tag, "expected Result")
    d = c.types[c.resolve(ty)["Adt"]["id"]["Adt"]]
    return d["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"]


def branch(c, out, good, err, tag):
    require(c.ty_name(out) == "core::ops::control_flow::ControlFlow", *tag, "branch type")
    ty = c.types[c.resolve(out)["Adt"]["id"]["Adt"]]
    variants = ty["kind"]["Enum"]
    require(len(variants) == 2, *tag, "ControlFlow variants")
    for i, name in enumerate(("Continue", "Break")):
        v = variants[i]
        require(v["id"] == i and v["name"] == name and len(v["fields"]) == 1 and
                v["discriminant"] == {"Scalar": {"Signed": ["Isize", str(i)]}},
                *tag, "ControlFlow variant", i)
    require(type_key(c, variants[0]["fields"][0]["ty"]) == type_key(c, good),
            *tag, "continue payload")
    never, bad = result_types(c, variants[1]["fields"][0]["ty"], tag)
    require(c.ty_name(never) == INFALLIBLE and type_key(c, bad) == type_key(c, err),
            *tag, "break payload")


def plumbing(c, decl, b, name):
    """Check the data layout used by the normal-return discriminant rules."""
    if not name.startswith(RESULT):
        return
    call = decl["body"]["Unstructured"]["body"][b]["terminator"]["kind"]["Call"]["call"]
    tag = path(decl), b, name
    src = call["args"][0]
    require(variable(src) is not None and local(call["dest"]) is not None, *tag, "result place")
    good, err = result_types(c, next(iter(src.values()))["ty"], tag)
    out = call["dest"]["ty"]
    op = name[len(RESULT):]
    if op == "branch":
        branch(c, out, good, err, tag)
    elif op in ("expect", "unwrap"):
        require(type_key(c, out) == type_key(c, good), *tag, "unwrap payload")
    else:
        new, bad = result_types(c, out, tag)
        if op == "from_residual":
            require(c.ty_name(good) == INFALLIBLE, *tag, "residual type")
        else:
            require(op in ("map", "map_err", "inspect"), *tag, "result operation")
            require(op == "map" or type_key(c, new) == type_key(c, good),
                    *tag, "mapped success type")
            require(op == "map_err" or type_key(c, bad) == type_key(c, err),
                    *tag, "mapped error type")


def projected(c, modules, instances):
    """Bind each projected internal reference to the direct or trait target."""
    impls = effects.methods(c)
    parts = [part for group in modules.values() for part in group]
    keys = {instances[f.key]["def_id"]: f.full_name for f, *_ in parts}
    calls = {}
    for f, _, _, selected, _, args, _ in parts:
        decl = instances[f.key]
        entries = {}
        for b in reachable(f):
            term = f.blocks[b]["terminator"]["kind"]
            if "Call" not in term:
                continue
            j = resolve(c, impls, decl, b)
            name = c.callee(term["Call"]["call"])
            entries[b] = j
            if b not in selected:
                require(j not in keys, f.key, b, "untracked internal call")
                plumbing(c, decl, b, name)
            else:
                expected = selected[b][2]
                require(j is not None and len(args[b][0]) == len(term["Call"]["call"]["args"]),
                        f.key, b, "projected arguments")
                if j in keys:
                    require(keys[j] == expected, f.key, b, "internal call target", expected)
                else:
                    require(b in modules.external[f.key], f.key, b, "missing external declaration")
        calls[f.key] = entries
    return calls
