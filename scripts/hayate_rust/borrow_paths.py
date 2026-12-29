"""Mutable argument paths for returning from release ULLBC frames.

Only follow owned fields and exclusive borrows. Shared references and
the listed leaf types have no logical writeback. Interior mutability
and the representation of imported types remain library contracts.
"""

from . import mir, ullbc
from .foreign import type_key
from .project import path, require

# Check the type arguments of these declarations as well. The vector
# model owns its elements and the opaque hash engines have no loaned
# state outside their logical value.
OWNED = {
    "alloc::vec::Vec": 2,
    "algebra::goldilocks::Goldilocks": 0,
    "algebra::extension::binomial_extension::BinomialExtensionField": 1,
    "merlin::transcript::Transcript": 0,
    "digest::core_api::wrapper::CoreWrapper": 1,
    "sha3::Shake256Core": 0,
}


def paths(c, t, base, stack=()):
    """Return unconditional paths. Reject unsupported conditional loans."""
    kind, data = ullbc.single(c.resolve(t))
    if kind in ("Literal", "FnPtr"):
        return []
    if kind == "Ref":
        _, inner, mode = data
        require(mode in ("Shared", "Mut"), "reference mode", mode)
        if mode == "Shared":
            return []
        return [base] + paths(c, inner, f".deref ({base})", stack)
    if kind == "Array":
        require(not paths(c, data[0], base, stack), "mutable reference in array", base)
        return []
    require(kind == "Adt", "unsupported type in mutable path", kind)
    if data["id"] == "Tuple":
        types = data["generics"]["types"]
        return [p for k, item in enumerate(types)
                for p in paths(c, item, f".field ({base}) (.tuple {len(types)}) {k}", stack)]
    ident = data["id"]["Adt"]
    ullbc.nat(ident)
    decl = c.types[ident]
    require(decl["def_id"] == ident and ident not in stack, "invalid loan layout", ident)
    trail = (*stack, ident)
    shape = decl["kind"]
    if shape == "Opaque":
        name = path(decl)
        require(name in OWNED, "unknown opaque loan layout", name)
        params = decl["item_meta"]["name"][-1].get("Instantiated", {})
        types = params.get("skip_binder", {}).get("types", [])
        require(len(types) == OWNED[name] and not any(paths(c, x, base, trail) for x in types),
                "unsupported opaque loan", name)
        return []
    tag, fields = ullbc.single(shape)
    if tag == "Enum":
        require(not any(paths(c, f["ty"], base, trail)
                        for variant in fields for f in variant["fields"]),
                "conditional mutable reference", ident)
        return []
    require(tag == "Struct", "unsupported aggregate loan layout", ident)
    return [p for k, item in enumerate(fields)
            for p in paths(c, item["ty"], f".field ({base}) (.adt {ident} none) {k}", trail)]


def signature(c, f, decl):
    inputs = decl["signature"]["inputs"]
    require(len(inputs) == f.arity, f.key, "parameter count")
    result = []
    for k, t in enumerate(inputs):
        slot = f.locals[k + 1]
        require(slot["index"] == k + 1 and type_key(c, slot["ty"]) == type_key(c, t),
                f.key, k, "parameter slot")
        result.extend(paths(c, t, f".arg {k}"))
    return result


def generate(c, modules, instances):
    rows = []
    for group in modules.values():
        for f, *_ in group:
            decl = instances[f.key]
            ps = signature(c, f, decl)
            if ps:
                rows.append((decl["def_id"], ps))
    return "\n".join([
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustUllbcEffects",
        "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace " + mir.NS, "",
        "def mutablePaths : Nat → List HayateRustUllbcEffects.Path",
        *(f"  | {ullbc.nat(owner)} => [{','.join(ps)}]" for owner, ps in sorted(rows)),
        "  | _ => []", "", "end " + mir.NS, "",
    ])
