"""Check the release declaration IDs used by the Lean public frame adapter."""

import re

from .project import path, require
from .proofs import args


SURFACES = {
    "Direct": ("v16", 6, 7),
    "Batch": ("batch16", ("slice", 6), 14),
    "Prefix": ("v17", ("slice", 6), 15),
    "Wired": ("wired", 16, 17),
}

PUBLIC = "snarks::packed_pbs::canonical::classical::"
RECORDS = {
    0: ("pcs::classical_profile::ProfileParameters", ("profile", "roles")),
    4: (PUBLIC + "VerifierSetup", ("profile_id", "hash_suite", "inner")),
    6: ("snarks::packed_pbs::Statement",
        ("left_a", "left_b", "right_a", "right_b", "output_a", "output_b")),
    11: ("snarks::packed_pbs::Error", (None,)),
    13: (PUBLIC + "public_key::Prepared", ("bundle", "setup")),
    16: (PUBLIC + "WiredProgram", ("inputs", "gates", "output_gates", "outputs")),
    50: (PUBLIC + "public_key::PublicSetup", ("verifier", "parameters")),
}


def declaration(c, ty):
    adt = c.resolve(ty).get("Adt")
    require(adt is not None, "expected an instantiated record", ty)
    if adt["id"] == "Tuple":
        require(adt["generics"]["types"] == [], "expected unit", ty)
        return ()
    return adt["id"]["Adt"]


def reference(c, ty):
    ref = c.resolve(ty).get("Ref")
    require(ref is not None and ref[2] == "Shared", "expected a shared reference", ty)
    inner = c.resolve(ref[1])
    if "Slice" in inner:
        return "slice", declaration(c, inner["Slice"])
    return declaration(c, ref[1])


def check_signature(c, f, name, args):
    sig = f["signature"]
    require(tuple(reference(c, x) for x in sig["inputs"]) == args, "entry arguments", name)
    require(declaration(c, sig["output"]) == 10, "entry return", name)


def check_result(c):
    result = c.types[10]
    require(path(result) == "core::result::Result" and result["def_id"] == 10, "result type")
    variants = result["kind"]["Enum"]
    require(len(variants) == 2, "result variants")
    for i, (name, payload) in enumerate((("Ok", ()), ("Err", 11))):
        variant = variants[i]
        tag = int(next(iter(variant["discriminant"]["Scalar"].values()))[1])
        require(variant["id"] == i == tag and variant["name"] == name, "result tag", name)
        fields = variant["fields"]
        require(len(fields) == 1 and declaration(c, fields[0]["ty"]) == payload,
                "result payload", name)


def vector_item(c, ty):
    vec = c.types[declaration(c, ty)]
    require(path(vec) == "alloc::vec::Vec", "statement vector")
    item, allocator = args(vec)["types"]
    require(c.ty_name(allocator) == "alloc::alloc::Global", "statement allocator")
    return item


def pair(c, ty):
    adt = c.resolve(ty).get("Adt")
    require(adt is not None and adt["id"] == "Tuple" and
            len(adt["generics"]["types"]) == 2, "statement pair")
    return adt["generics"]["types"]


def check_statements(c):
    fields = c.types[6]["kind"]["Struct"]
    for i, field in enumerate(fields):
        ty = field["ty"]
        if i % 2 == 0:
            require(reference(c, ty) == ("slice", 2), "coefficient slice", i)
        else:
            require(declaration(c, ty) == 2, "scalar coefficient", i)
    inputs, gates, indices, outputs = [
        vector_item(c, f["ty"]) for f in c.types[16]["kind"]["Struct"]]
    for ty in (inputs, outputs):
        xs, scalar = pair(c, ty)
        require(declaration(c, vector_item(c, xs)) == declaration(c, scalar) == 2,
                "ciphertext coefficients")
    require([declaration(c, x) for x in pair(c, gates)] == [60, 60], "wire pair")
    usize = {"Literal": {"UInt": "Usize"}}
    require(c.resolve(indices) == usize, "output gate index")
    decl = c.types[60]
    require(decl["def_id"] == 60 and path(decl) == PUBLIC + "WireRef", "reference type")
    variants = decl["kind"]["Enum"]
    require(len(variants) == 2, "reference variants")
    for i, (v, name) in enumerate(zip(variants, ("ProgramInput", "GateOutput"), strict=True)):
        tag = int(next(iter(v["discriminant"]["Scalar"].values()))[1])
        require(v["id"] == i == tag and v["name"] == name, "reference tag")
        require(len(v["fields"]) == 1 and c.resolve(v["fields"][0]["ty"]) == usize,
                "reference index")


def check(c, functions):
    for idx, (title, fields) in RECORDS.items():
        decl = c.types[idx]
        require(decl["def_id"] == idx and path(decl) == title, "public type", title)
        require(tuple(f["name"] for f in decl["kind"]["Struct"]) == fields,
                "public field order", title)
    ready = c.types[13]["kind"]["Struct"]
    require(reference(c, ready[0]["ty"]) == 0 and declaration(c, ready[1]["ty"]) == 50,
            "prepared fields")
    require(declaration(c, c.types[50]["kind"]["Struct"][0]["ty"]) == 4,
            "public verifier key")
    check_result(c)
    check_statements(c)
    for suffix, (body, stmt, proof) in SURFACES.items():
        for key in ("callReady" + suffix, "serve" + suffix):
            check_signature(c, functions[key], key, (13, stmt, proof))
        for key in ("call" + suffix, body):
            check_signature(c, functions[key], key, (0, 4, stmt, proof))


def check_scalars(gold, extension):
    """The two algebra declarations have hidden fields in this ULLBC crate."""
    fields = re.findall(r"^pub struct Goldilocks\b[^;]*;", gold, re.MULTILINE)
    require([" ".join(d.split()) for d in fields] == ["pub struct Goldilocks(u64);"],
            "Goldilocks storage")
    fields = re.findall(r"^pub struct BinomialExtensionField\b[^}]*}", extension, re.MULTILINE)
    require([" ".join(d.split()) for d in fields] == [
        "pub struct BinomialExtensionField<F, const D: usize> { pub(crate) value: [F; D], }"],
        "extension storage")


def sources(rust):
    src = rust / "algebra/src"
    check_scalars((src / "goldilocks/mod.rs").read_text(),
                  (src / "extension/binomial_extension.rs").read_text())
