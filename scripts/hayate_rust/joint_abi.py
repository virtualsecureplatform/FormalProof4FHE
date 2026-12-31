"""Declaration identities used by the projected public Rust entry proofs."""

from . import entry_abi as abi
from .project import path, require
from .proofs import args

# Check the field types as well as their positions. Monomorphization changes
# most IDs and adds the two projection digests to the profile descriptor.
RECORDS = {
    4: abi.RECORDS[6],
    10: abi.RECORDS[11],
    14: abi.RECORDS[16],
}
SETUP = {
    0: (abi.CLASSICAL + "ProfileParameters", (
        ("profile", 20), ("roles", ("array", 1, 4)))),
    1: (abi.WHIR + "batchfold::projected::Parameters", (
        ("geometry", 16), ("code", 17), ("context", 3), ("role", "Usize"))),
    2: (abi.PUBLIC + "VerifierSetup", (
        ("profile_id", 3), ("hash_suite", "&str"), ("inner", 21))),
    3: abi.SETUP[5],
    16: (abi.WHIR + "Parameters", (
        ("logical_vars", "Usize"), ("width", "Usize"), ("lane_vars", "Usize"),
        ("base_modulus", 32), ("extension_degree", "Usize"),
        ("basis_products", ("vec", 5)), ("zk_blinding", "Bool"),
        ("inner", 61), ("batchfold", 62))),
    20: (abi.CLASSICAL + "ClassicalProfile", (
        ("version", "U32"), ("specification", 64), ("prime", 32),
        ("extension_degree", "Usize"), ("basis_products", ("vec", "U128")),
        ("merkle_suite", "&str"), ("transcript_suite", "&str"),
        ("pow_bits", "Usize"), ("zk_blinding", "Bool"), ("projection", 66))),
    21: ("snarks::packed_pbs::VerifierSetup", (
        ("config", 47), ("br", 67), ("ks", 68), ("ks_embedded_in_br", 69))),
    47: abi.SETUP[53],
    64: (abi.CLASSICAL + "Specification", (
        ("backend", 241), ("roles", ("array", 242, 4)),
        ("blowup", "Usize"), ("fragment_vars", 169))),
    67: ("snarks::packed_bootstrap_key::PublicKey", (
        ("roots", ("vec", 70)), ("context", 3), ("polynomial_size", "Usize"),
        ("rounds", "Usize"), ("basis_bits", "U32"))),
    68: ("snarks::packed_key_switch::ExpectedKey", (
        ("config", 243), ("context", 3), ("roots", ("vec", 70)))),
    70: ("pcs::matrix_weighted::Commitment", (("root", 3),)),
    237: ("pcs::whir::Parameters", (
        ("num_vars", "Usize"), ("blowup", "Usize"), ("folding_factors", ("vec", "Usize")),
        ("domain_shifts", ("vec", "Usize")), ("queries", ("vec", "Usize")),
        ("final_vars", "Usize"), ("domain_root", 5), ("pow_bits", "Usize"),
        ("beep_samples", "Usize"), ("_ext", 439))),
    238: ("pcs::whir::LiftParameters", (
        ("total_vars", "Usize"), ("lift_vars", "Usize"), ("num_rows", "Usize"),
        ("inner", 237), ("zk_tail_len", "Usize"))),
    439: abi.SETUP[262],
    242: (abi.CLASSICAL + "Role", (
        ("num_vars", "Usize"), ("width", "Usize"), ("queries", "Usize"),
        ("left_vars", 169), ("block_width", 169))),
    243: abi.SETUP[265],
}
ENUMS = {
    61: (abi.WHIR + "InnerParams", (("Plain", 237), ("Lifted", 238))),
    62: abi.SETUP_ENUMS[22],
    66: ("core::option::Option", (("None", None), ("Some", ("array", 3, 2)))),
    69: ("core::option::Option", (("None", None), ("Some", 70))),
    169: abi.SETUP_ENUMS[194],
    241: abi.SETUP_ENUMS[263],
}
SURFACES = [(4, 6), (("slice", 4), 12), (("slice", 4), 13), (14, 15)]


def check(c):
    abi.check_records(c, RECORDS)
    abi.check_setup(c, records=SETUP, enums=ENUMS, owned=32)
    abi.check_statements(c, statement=4, program=14, gold=5, wire=54)
    abi.check_result(c, record=9, error=10)
    require(path(c.types[5]) == "algebra::goldilocks::Goldilocks", "projected field")
    require(path(c.types[17]) == "alloc::sync::Arc", "projected code pointer")
    require(list(map(c.ty_name, args(c.types[17])["types"])) == [
        "pcs::projected::joint::Code", "alloc::alloc::Global"], "projected code instance")
    for j, (stmt, proof) in enumerate(SURFACES):
        for i in (j, j + 4):
            f = c.functions[i]
            require(f["def_id"] == i and not f["signature"]["is_unsafe"], "public entry", i)
            abi.check_signature(c, f, path(f), (0, 2, stmt, proof), result=9)
