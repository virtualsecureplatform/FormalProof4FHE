"""Check the release declaration IDs used by the Lean public frame adapter."""

import re

from .project import path, require
from .proofs import args, constant


SURFACES = {
    "Direct": ("v16", 6, 7),
    "Batch": ("batch16", ("slice", 6), 14),
    "Prefix": ("v17", ("slice", 6), 15),
    "Wired": ("wired", 16, 17),
}

PUBLIC = "snarks::packed_pbs::canonical::classical::"
RECORDS = {
    6: ("snarks::packed_pbs::Statement",
        ("left_a", "left_b", "right_a", "right_b", "output_a", "output_b")),
    11: ("snarks::packed_pbs::Error", (None,)),
    13: (PUBLIC + "public_key::Prepared", ("bundle", "setup")),
    16: (PUBLIC + "WiredProgram", ("inputs", "gates", "output_gates", "outputs")),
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


def check_signature(c, f, name, args, *, result=10):
    sig = f["signature"]
    require(tuple(reference(c, x) for x in sig["inputs"]) == args, "entry arguments", name)
    require(declaration(c, sig["output"]) == result, "entry return", name)


def check_result(c, *, record=10, error=11):
    result = c.types[record]
    require(path(result) == "core::result::Result" and result["def_id"] == record, "result type")
    variants = result["kind"]["Enum"]
    require(len(variants) == 2, "result variants")
    for i, (name, payload) in enumerate((("Ok", ()), ("Err", error))):
        variant = variants[i]
        tag = int(next(iter(variant["discriminant"]["Scalar"].values()))[1])
        require(variant["id"] == i == tag and variant["name"] == name, "result tag", name)
        fields = variant["fields"]
        require(len(fields) == 1 and declaration(c, fields[0]["ty"]) == payload,
                "result payload", name)


# These IDs are used by Native.KeyMemory. Check field types as well as
# declaration order. In particular usize and u32 carry different limits.
CLASSICAL = "pcs::classical_profile::"
WHIR = "pcs::matrix_weighted::whir::"
SETUP = {
    0: (CLASSICAL + "ProfileParameters", (
        ("profile", 23), ("roles", ("array", 1, 4)))),
    1: (WHIR + "Parameters", (
        ("logical_vars", "Usize"), ("width", "Usize"), ("lane_vars", "Usize"),
        ("base_modulus", 18), ("extension_degree", "Usize"),
        ("basis_products", ("vec", 2)), ("zk_blinding", "Bool"),
        ("inner", 21), ("batchfold", 22))),
    4: (PUBLIC + "VerifierSetup", (
        ("profile_id", 5), ("hash_suite", "&str"), ("inner", 24))),
    5: ("pcs::utils::hash::Digest512", ((None, ("array", "U8", 64)),)),
    23: (CLASSICAL + "ClassicalProfile", (
        ("version", "U32"), ("specification", 69), ("prime", 18),
        ("extension_degree", "Usize"), ("basis_products", ("vec", "U128")),
        ("merkle_suite", "&str"), ("transcript_suite", "&str"),
        ("pow_bits", "Usize"), ("zk_blinding", "Bool"))),
    24: ("snarks::packed_pbs::VerifierSetup", (
        ("config", 53), ("br", 71), ("ks", 72), ("ks_embedded_in_br", 73))),
    50: (PUBLIC + "public_key::PublicSetup", (
        ("verifier", 4), ("parameters", ("array", 5, 8)))),
    53: ("snarks::packed_pbs::Config", (
        ("n", "Usize"), ("lwe", "Usize"), ("br_bits", "U32"),
        ("ks_bits", "U32"), ("lut_step", "Usize"), ("repetitions", "Usize"))),
    67: ("pcs::whir::Parameters", (
        ("num_vars", "Usize"), ("blowup", "Usize"), ("folding_factors", ("vec", "Usize")),
        ("domain_shifts", ("vec", "Usize")), ("queries", ("vec", "Usize")),
        ("final_vars", "Usize"), ("domain_root", 2), ("pow_bits", "Usize"),
        ("beep_samples", "Usize"), ("_ext", 262))),
    68: ("pcs::whir::LiftParameters", (
        ("total_vars", "Usize"), ("lift_vars", "Usize"), ("num_rows", "Usize"),
        ("inner", 67), ("zk_tail_len", "Usize"))),
    69: (CLASSICAL + "Specification", (
        ("backend", 263), ("roles", ("array", 264, 4)),
        ("blowup", "Usize"), ("fragment_vars", 194))),
    71: ("snarks::packed_bootstrap_key::PublicKey", (
        ("roots", ("vec", 74)), ("context", 5), ("polynomial_size", "Usize"),
        ("rounds", "Usize"), ("basis_bits", "U32"))),
    72: ("snarks::packed_key_switch::ExpectedKey", (
        ("config", 265), ("context", 5), ("roots", ("vec", 74)))),
    74: ("pcs::matrix_weighted::Commitment", (("root", 5),)),
    262: ("core::marker::PhantomData", ()),
    264: (CLASSICAL + "Role", (
        ("num_vars", "Usize"), ("width", "Usize"), ("queries", "Usize"),
        ("left_vars", 194), ("block_width", 194))),
    265: ("snarks::packed_key_switch::Config", (
        ("n", "Usize"), ("lwe", "Usize"), ("bits", "U32"), ("repetitions", "Usize"))),
}
SETUP_ENUMS = {
    21: (WHIR + "InnerParams", (("Plain", 67), ("Lifted", 68))),
    22: ("core::option::Option", (("None", None), ("Some", ()))),
    73: ("core::option::Option", (("None", None), ("Some", 74))),
    194: ("core::option::Option", (("None", None), ("Some", "Usize"))),
    263: (CLASSICAL + "Backend", (
        ("Brakedown", None), ("Polyfrim", None), ("FragmentedPipfri", None),
        ("PolyfrimDictionary", None), ("FragmentedPipfriVirtual", None), ("Whir", None))),
}


def vector_item(c, ty):
    return vector_element(c, c.types[declaration(c, ty)])


def vector_element(c, vec):
    require(path(vec) == "alloc::vec::Vec", "statement vector")
    item, allocator = args(vec)["types"]
    require(c.ty_name(allocator) == "alloc::alloc::Global", "statement allocator")
    return item


def pair(c, ty):
    adt = c.resolve(ty).get("Adt")
    require(adt is not None and adt["id"] == "Tuple" and
            len(adt["generics"]["types"]) == 2, "statement pair")
    return adt["generics"]["types"]


def check_statements(c, *, statement=6, program=16, gold=2, wire=60):
    fields = c.types[statement]["kind"]["Struct"]
    for i, field in enumerate(fields):
        ty = field["ty"]
        if i % 2 == 0:
            require(reference(c, ty) == ("slice", gold), "coefficient slice", i)
        else:
            require(declaration(c, ty) == gold, "scalar coefficient", i)
    inputs, gates, indices, outputs = [
        vector_item(c, f["ty"]) for f in c.types[program]["kind"]["Struct"]]
    for ty in (inputs, outputs):
        xs, scalar = pair(c, ty)
        require(declaration(c, vector_item(c, xs)) == declaration(c, scalar) == gold,
                "ciphertext coefficients")
    require([declaration(c, x) for x in pair(c, gates)] == [wire, wire], "wire pair")
    usize = {"Literal": {"UInt": "Usize"}}
    require(c.resolve(indices) == usize, "output gate index")
    decl = c.types[wire]
    require(decl["def_id"] == wire and path(decl) == PUBLIC + "WireRef", "reference type")
    variants = decl["kind"]["Enum"]
    require(len(variants) == 2, "reference variants")
    for i, (v, name) in enumerate(zip(variants, ("ProgramInput", "GateOutput"), strict=True)):
        tag = int(next(iter(v["discriminant"]["Scalar"].values()))[1])
        require(v["id"] == i == tag and v["name"] == name, "reference tag")
        require(len(v["fields"]) == 1 and c.resolve(v["fields"][0]["ty"]) == usize,
                "reference index")


def setup_kind(c, ty):
    t = c.resolve(ty)
    if "Literal" in t:
        lit = t["Literal"]
        return "Bool" if lit == "Bool" else lit["UInt"]
    if "Array" in t:
        elt, n = t["Array"]
        return "array", setup_kind(c, elt), constant(n)
    if "Ref" in t:
        region, inner, borrow = t["Ref"]
        require(region == "Static" and borrow == "Shared" and
                c.resolve(inner).get("Adt", {}).get("id") == {"Builtin": "Str"}, "suite reference")
        return "&str"
    idx = declaration(c, ty)
    if idx != () and path(c.types[idx]) == "alloc::vec::Vec":
        return "vec", setup_kind(c, vector_item(c, ty))
    return idx


def check_layout(c, records, enums, kind=setup_kind):
    for idx, (name, fields) in records.items():
        decl = c.types[idx]
        require(decl["def_id"] == idx and path(decl) == name, "setup record", name)
        actual = tuple((f["name"], kind(c, f["ty"])) for f in decl["kind"]["Struct"])
        require(actual == fields, "setup fields", name, actual)
    for idx, (name, expected) in enums.items():
        decl = c.types[idx]
        require(decl["def_id"] == idx and path(decl) == name, "setup enum", name)
        variants = decl["kind"]["Enum"]
        require(len(variants) == len(expected), "setup variants", name)
        for i, (tag, payload) in enumerate(expected):
            variant = variants[i]
            disc = int(next(iter(variant["discriminant"]["Scalar"].values()))[1])
            require(variant["id"] == disc == i and variant["name"] == tag, "setup tag", name)
            fields = variant["fields"]
            require(len(fields) == int(payload is not None) and
                    (not fields or kind(c, fields[0]["ty"]) == payload),
                    "setup payload", name, tag)


def check_setup(c, *, records=SETUP, enums=SETUP_ENUMS, owned=18):
    check_layout(c, records, enums)
    string = c.types[owned]
    require(string["def_id"] == owned and path(string) == "alloc::string::String" and
            string["kind"] == "Opaque", "owned string")


def check_records(c, records):
    for idx, (title, fields) in records.items():
        decl = c.types[idx]
        require(decl["def_id"] == idx and path(decl) == title, "public type", title)
        require(tuple(f["name"] for f in decl["kind"]["Struct"]) == fields,
                "public field order", title)


def check(c, functions):
    check_records(c, RECORDS)
    ready = c.types[13]["kind"]["Struct"]
    require(reference(c, ready[0]["ty"]) == 0 and declaration(c, ready[1]["ty"]) == 50,
            "prepared fields")
    check_setup(c)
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
