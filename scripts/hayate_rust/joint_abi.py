"""Declaration identities used by the projected public Rust entry proofs."""

import re

from . import entry_abi as abi
from .project import path, require
from .proofs import args, constant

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
    49: ("snarks::packed_pbs::canonical::GeneralPbsStatement", (
        ("input_a", ("vec", 5)), ("input_b", 5), ("lut", ("vec", 5)),
        ("output_a", ("vec", 5)), ("output_b", 5))),
    64: (abi.CLASSICAL + "Specification", (
        ("backend", 241), ("roles", ("array", 242, 4)),
        ("blowup", "Usize"), ("fragment_vars", 169))),
    67: ("snarks::packed_bootstrap_key::PublicKey", (
        ("roots", ("vec", 70)), ("context", 3), ("polynomial_size", "Usize"),
        ("rounds", "Usize"), ("basis_bits", "U32"))),
    68: ("snarks::packed_key_switch::ExpectedKey", (
        ("config", 243), ("context", 3), ("roots", ("vec", 70)))),
    70: ("pcs::matrix_weighted::Commitment", (("root", 3),)),
    150: ("algebra::matrix_weighted::MatrixPair", (("zero", 268), ("one", 268))),
    171: ("pcs::matrix_weighted::backend::DeferredStageClaim", (
        ("table_indices", ("vec", "Usize")), ("queries", ("vec", ("vec", 150))),
        ("values_per_table", ("vec", ("vec", ("vec", 5)))), ("ntt_poly_size", 169))),
    176: ("pcs::whir::LiftRowLayout", (
        ("phys_rows", "Usize"), ("row_map", ("vec", 169)))),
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
    144: ("core::ops::range::Range", (("start", "Usize"), ("end", "Usize"))),
}
ENUMS = {
    51: ("core::result::Result", (("Ok", ("vec", 49)), ("Err", 10))),
    59: (abi.PUBLIC + "wiring::WireError", (
        ("Dimension", None), ("Output", None), ("Input", None), ("Forward", None))),
    60: ("core::result::Result", (("Ok", ("vec", 4)), ("Err", 59))),
    61: (abi.WHIR + "InnerParams", (("Plain", 237), ("Lifted", 238))),
    62: abi.SETUP_ENUMS[22],
    66: ("core::option::Option", (("None", None), ("Some", ("array", 3, 2)))),
    69: ("core::option::Option", (("None", None), ("Some", 70))),
    169: abi.SETUP_ENUMS[194],
    241: abi.SETUP_ENUMS[263],
}
SURFACES = [(4, 6), (("slice", 4), 12), (("slice", 4), 13), (14, 15)]


PREFIX_SCAN = "snarks::packed_pbs::canonical::verify_prefix_virtual_gkr_inner::"
KEY_SCAN = "snarks::packed_key_switch::canonical::protocol::verify_batch_virtual_fused_gkr_inner::"
# any, call_mut, closure identity, iterator, Vec row, captured type, label
PREDICATES = (
    (569, 1105, 388, 387, 77, "Usize", "coMismatch"),
    (570, 1107, 389, 198, 26, 47, "accMismatch"),
    (571, 1109, 390, 387, 77, "Usize", "borrowMismatch"),
    (1086, 1746, 642, 198, 26, "Usize", "digitMismatch"),
)
PREFLIGHT = {
    74: ("validateValues", "pcs::matrix_weighted::backend::CanonicalPcs::validate_values"),
    **{callback: (name, (KEY_SCAN if tag == 642 else PREFIX_SCAN) + "impl::call_mut")
       for _, callback, tag, _, _, _, name in PREDICATES},
}


def borrowed(c, ty, mode):
    ref = c.resolve(ty).get("Ref")
    require(ref is not None and ref[2] == mode, "preflight reference", ty, mode)
    return ref[1]


def check_callback(c, scan, callback, tag, it, row, capture, label):
    any_fn, call = c.functions[scan], c.functions[callback]
    require(path(any_fn) == "core::slice::iter::impl::any" and
            path(call) == PREFLIGHT[callback][1], "slice callback", label)
    for i, d in [(scan, any_fn), (callback, call)]:
        require(d["def_id"] == i and not d["signature"]["is_unsafe"] and
                c.resolve(d["signature"]["output"]) == {"Literal": "Bool"},
                "predicate declaration", label)
    iterator, closure = any_fn["signature"]["inputs"]
    receiver, arguments = call["signature"]["inputs"]
    require(abi.declaration(c, borrowed(c, iterator, "Mut")) == it and
            abi.declaration(c, closure) == tag == abi.declaration(c, borrowed(c, receiver, "Mut")),
            "predicate receiver", label)
    fields = c.types[tag]["kind"]["Struct"]
    require(len(fields) == 1 and
            abi.setup_kind(c, borrowed(c, fields[0]["ty"], "Shared")) == capture,
            "predicate capture", label)
    args = c.resolve(arguments)["Adt"]
    require(args["id"] == "Tuple" and len(args["generics"]["types"]) == 1 and
            abi.reference(c, args["generics"]["types"][0]) == row,
            "predicate row", label)


def check_preflight(c):
    for spec in PREDICATES:
        check_callback(c, *spec)
    d = c.functions[74]
    require(d["def_id"] == 74 and path(d) == PREFLIGHT[74][1], "projected value check")
    abi.check_signature(c, d, path(d), (1, ("slice", 5)), result=120)
    abi.check_result(c, record=120, error=121)
    for i, name, receiver, result in [
        (158, "core::iter::range::impl::next", 144, 169),
        (177, "core::slice::iter::impl::next", 198, 199),
    ]:
        method = c.functions[i]
        sig = method["signature"]
        require(method["def_id"] == i and path(method) == name and not sig["is_unsafe"] and
                len(sig["inputs"]) == 1 and
                abi.declaration(c, borrowed(c, sig["inputs"][0], "Mut")) == receiver and
                abi.declaration(c, sig["output"]) == result, "iterator step", i)
    for i, record in [(86, 77), (87, 26)]:
        sig = c.functions[i]["signature"]
        require(len(sig["inputs"]) == 1 and abi.reference(c, sig["inputs"][0]) == record and
                abi.setup_kind(c, sig["output"]) == "Usize", "row length", i)
    for i, record, it in [(568, 77, 387), (401, 26, 198)]:
        sig = c.functions[i]["signature"]
        require(len(sig["inputs"]) == 1 and abi.reference(c, sig["inputs"][0]) == ("slice", record)
                and abi.declaration(c, sig["output"]) == it, "slice iterator", i)
    option = c.types[199]
    require(path(option) == "core::option::Option", "row option")
    empty, present = option["kind"]["Enum"]
    for i, v in enumerate((empty, present)):
        require(v["id"] == i == int(next(iter(v["discriminant"]["Scalar"].values()))[1]),
                "row option tag", i)
    require(empty["name"] == "None" and not empty["fields"] and present["name"] == "Some"
            and len(present["fields"]) == 1 and abi.reference(c, present["fields"][0]["ty"]) == 26,
            "row option payload")


def roster_kind(c, ty):
    raw = c.resolve(ty)
    if "Ref" in raw:
        _, inner, mode = raw["Ref"]
        require(mode == "Shared", "expected a shared reference", ty)
        return "shared", roster_kind(c, inner)
    if "Slice" in raw:
        return "slice", roster_kind(c, raw["Slice"])
    if "Array" in raw:
        item, length = raw["Array"]
        return "array", roster_kind(c, item), constant(length)
    if "Literal" in raw:
        return abi.setup_kind(c, ty)
    if raw.get("Adt", {}).get("id") == "Tuple":
        return tuple(roster_kind(c, item) for item in raw["Adt"]["generics"]["types"])
    return abi.declaration(c, ty)


def check_single_reads(c):
    roots = ("shared", ("slice", 70))
    for i, name, receiver, result in [
        (77, abi.WHIR + "batchfold::projected::impl::width", ("shared", 1), "Usize"),
        (78, "snarks::packed_pbs::impl::decomposition", ("shared", 47), 124),
        (80, "snarks::packed_decomposition::impl::num_digits", ("shared", 122), 127),
        (86, "alloc::vec::impl::len", ("shared", 77), "Usize"),
        (97, "alloc::vec::impl::deref", ("shared", 77), roots),
        (291, "core::slice::impl::len", roots, "Usize"),
        (947, "snarks::packed_key_switch::impl::digits", ("shared", 243), 587),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                [roster_kind(c, x) for x in sig["inputs"]] == [receiver] and
                roster_kind(c, sig["output"]) == result, "single-gate read", name)

    f = c.functions[946]
    sig = f["signature"]
    fields = ("shared", ("slice", 5))
    require(f["def_id"] == 946 and not sig["is_unsafe"] and
            path(f) == "snarks::packed_key_switch::canonical::protocol::bind_virtual_input_ntt" and
            len(sig["inputs"]) == 7 and abi.declaration(c, borrowed(c, sig["inputs"][0], "Mut")) == 39
            and [roster_kind(c, x) for x in sig["inputs"][1:]] ==
            [("shared", 91), ("shared", 68), fields, fields, 5, roots] and
            roster_kind(c, sig["output"]) == 182, "key-switch input binder")


def check_parameters(c):
    role = ("shared", 1)
    abi.check_layout(c, {
        43: ("snarks::packed_pbs::canonical::Parameters", (
            ("coefficients", role), ("evaluations", role), ("key", role),
            ("inputs", role), ("borrows", role), ("helper", role),
            ("accumulators", ("array", role, 4)), ("monomial", role), ("final_stage", 91))),
        91: ("snarks::packed_key_switch::canonical::protocol::Parameters", (
            ("coefficients", role), ("evaluations", role), ("key", role),
            ("input", role), ("borrows", role), ("helper", role))),
    }, {}, roster_kind)
    f = c.functions[22]
    sig = f["signature"]
    require(f["def_id"] == 22 and path(f) == abi.PUBLIC + "parameters" and not sig["is_unsafe"]
            and [roster_kind(c, ty) for ty in sig["inputs"]] == [("shared", 0)]
            and roster_kind(c, sig["output"]) == 43, "parameters signature")


def check_rosters(c):
    # The translated helpers operate on copies of shared references. Check
    # the borrowing mode even when the pointed-to value has the same type.
    root = ("shared", 70)
    roots = ("shared", ("slice", 70))
    grid = ("shared", ("slice", 77))
    columns = ("shared", ("slice", 136))
    params = ("shared", 1)
    abi.check_layout(c, {
        136: ("snarks::packed_oracle::CanonicalVerifierOracle",
              (("parameters", params), ("commitment", root))),
    }, {
        175: ("core::option::Option", (("None", None), ("Some", root))),
        217: ("core::result::Result", (("Ok", 174), ("Err", ()))),
        218: ("core::option::Option", (("None", None), ("Some", roots))),
    }, roster_kind)
    for i, item in [(77, 70), (135, 136), (174, root)]:
        vec = c.types[i]
        require(vec["def_id"] == i and roster_kind(c, abi.vector_element(c, vec)) == item,
                "roster vector", i)
    for i, name, inputs, output in [
        (353, "snarks::packed_oracle::key_columns", (params, roots), 135),
        (135, "snarks::virtual_schedule::direct_roots", (roots, 175, columns, roots), 174),
        (195, "snarks::virtual_schedule::batch_roots",
         ("Usize", "Usize", grid, 218, grid, columns), 217),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(roster_kind(c, x) for x in sig["inputs"]) == inputs and
                roster_kind(c, sig["output"]) == output, "roster signature", name)


def check_packed_table(src):
    # Charon hides the fields. The Aeneas adapter reads this declaration
    # and the heap representation uses this exact order.
    fields = re.findall(r"^pub struct PackedTable\b[^}]*}", src, re.MULTILINE)
    require([" ".join(d.split()) for d in fields] == [
        "pub struct PackedTable<F> { num_vars: usize, width: usize, values: Vec<F>, }"],
        "projected packed table fields")


def check_switch_tables(c):
    table = c.types[581]
    require(table["def_id"] == 581 and path(table) == "algebra::matrix_weighted::PackedTable"
            and table["kind"] == "Opaque"
            and [abi.declaration(c, ty) for ty in args(table)["types"]] == [5],
            "projected packed table instance")
    for i, item in [(24, 25), (25, 26), (26, 5), (149, 150), (184, 77), (357, 83), (639, 581)]:
        vec = c.types[i]
        require(vec["def_id"] == i and abi.declaration(c, abi.vector_element(c, vec)) == item,
                "switch vector", i)
    single = (26, 26, 5, 581)
    batch = (25, 25, 26, 639)
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    abi.check_layout(c, {
        183: ("snarks::packed_key_switch::Error", ((None, 32),)),
    }, {
        37: ("core::convert::Infallible", ()),
        182: (result, (("Ok", ()), ("Err", 183))),
        582: (flow, (("Continue", single), ("Break", 583))),
        583: (result, (("Ok", 37), ("Err", 183))),
        584: (result, (("Ok", single), ("Err", 183))),
        585: (flow, (("Continue", ()), ("Break", 583))),
        586: (flow, (("Continue", "Usize"), ("Break", 583))),
        587: (result, (("Ok", "Usize"), ("Err", 183))),
        640: (flow, (("Continue", batch), ("Break", 583))),
        641: (result, (("Ok", batch), ("Err", 183))),
    }, roster_kind)

    def view(elt):
        return "shared", ("slice", elt)

    head = (("shared", 91), ("shared", 243))
    check = (("shared", 1), "U32")
    words = view(5)
    base = "snarks::packed_key_switch::canonical::protocol::checked::"
    branch = "core::result::impl::branch"
    vec = "alloc::vec::impl::"
    for i, name, inputs, output in [
        (152, vec + "len", (("shared", 184),), "Usize"),
        (153, vec + "len", (("shared", 25),), "Usize"),
        (156, vec + "index", (("shared", 184), "Usize"), ("shared", 77)),
        (157, "core::iter::traits::collect::impl::into_iter", (144,), 144),
        (160, vec + "index", (("shared", 25), "Usize"), ("shared", 26)),
        (164, vec + "len", (("shared", 24),), "Usize"),
        (165, vec + "deref", (("shared", 24),), view(25)),
        (175, vec + "into_iter", (("shared", 25),), 198),
        (178, vec + "deref", (("shared", 25),), view(26)),
        (503, vec + "index", (("shared", 24), "Usize"), ("shared", 25)),
        (941, base + "endpoint", head + (words, words, 5), 584),
        (942, branch, (584,), 582),
        (948, branch, (587,), 586),
        (957, base + "known", check + (("shared", 581), view(150), view(26)), 182),
        (1073, "core::slice::impl::len", (view(words),), "Usize"),
        (1074, vec + "len", (("shared", 357),), "Usize"),
        (1075, base + "batch", head + (view(words), view(words), words), 641),
        (1076, branch, (641,), 640),
        (1085, base + "all_known", check + (view(581), view(149), view(25)), 182),
        (1088, vec + "index", (("shared", 357), "Usize"), ("shared", 83)),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(roster_kind(c, x) for x in sig["inputs"]) == inputs and
                roster_kind(c, sig["output"]) == output, "switch table signature", name)


def point_kind(c, ty):
    raw = c.resolve(ty)
    if "Ref" in raw and raw["Ref"][2] == "Mut":
        return "mutable", abi.declaration(c, raw["Ref"][1])
    if "FnDef" in raw:
        return "function", raw["FnDef"]["skip_binder"]["kind"]["Fun"]["Regular"]
    return roster_kind(c, ty)


def check_point(c):
    # matrixPoint, virtual_public_input_query and both consumers. Context and
    # shape errors cross different map_err boundaries on this path.
    grid = c.types[148]
    require(grid["def_id"] == 148 and abi.declaration(c, abi.vector_element(c, grid)) == 149,
            "point grid")
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    base = "snarks::packed_key_switch::canonical::protocol::"
    abi.check_layout(c, {372: ("algebra::matrix_weighted::ShapeError", ((None, "&str"),))}, {})
    abi.check_layout(c, {
        647: (base + "verify_batch_virtual_fused_gkr_inner::closure#1", ((None, ("mutable", 39)),)),
    }, {
        279: (result, (("Ok", 3), ("Err", 121))),
        399: (result, (("Ok", 149), ("Err", 372))),
        402: (result, (("Ok", 150), ("Err", 372))),
        591: (flow, (("Continue", 149), ("Break", 583))),
        592: (result, (("Ok", 149), ("Err", 183))),
        634: (result, (("Ok", 37), ("Err", 372))),
        645: (flow, (("Continue", 148), ("Break", 583))),
        646: (result, (("Ok", 148), ("Err", 183))),
        661: (flow, (("Continue", 150), ("Break", 634))),
        898: (flow, (("Continue", 3), ("Break", 583))),
        899: (result, (("Ok", 3), ("Err", 183))),
    }, point_kind)
    label = ("shared", ("slice", "U8"))
    fields = ("shared", ("slice", 5))
    transcript = ("mutable", 39)
    params = ("shared", 1)
    append = "helper::transcript::impl::append_message"
    convert = "snarks::packed_key_switch::convert"
    residual = "core::result::impl::from_residual"
    vec = "alloc::vec::impl::"
    branch = "core::result::impl::branch"
    for i, name, inputs, output in [
        (73, vec + "deref", (("shared", 26),), fields),
        (109, abi.WHIR + "batchfold::projected::impl::num_vars", (params,), "Usize"),
        (287, abi.WHIR + "batchfold::projected::impl::context", (params,), 279),
        (324, "alloc::slice::impl::to_vec", (fields,), 26),
        (325, "pcs::matrix_weighted::backend::CanonicalPcs::normalize_values", (params, 26), 26),
        (486, "helper::transcript::impl::get_vec_challenge", (transcript, label, "Usize"), 26),
        (489, vec + "with_capacity", ("Usize",), 148),
        (495, vec + "push", (("mutable", 148), 149), ()),
        (520, append, (transcript, label, ("shared", 24)), ()),
        (584, "snarks::virtual_queries::point", (transcript, "Usize", "Usize", label), 399),
        (587, "sumcheck::packed::challenge_pair", (fields,), 402),
        (602, vec + "with_capacity", ("Usize",), 149),
        (604, vec + "push", (("mutable", 149), 150), ()),
        (756, append, (transcript, label, ("shared", 25)), ()),
        (952, convert, (121,), 183),
        (955, base + "virtual_public_input_query", (transcript, params, ("shared", 581)), 592),
        (956, branch, (592,), 591),
        (1081, "snarks::virtual_queries::visit_gates",
         ("Usize", params, ("shared", 639), ("mutable", 647)), 646),
        (1082, branch, (646,), 645),
        (1083, vec + "deref", (("shared", 639),), ("shared", ("slice", 581))),
        (1084, vec + "deref", (("shared", 148),), ("shared", ("slice", 149))),
        (1154, branch, (402,), 661),
        (1155, residual, (634,), 399),
        (1643, "core::result::impl::map_err", (279, ("function", 952)), 899),
        (1644, branch, (899,), 898),
        (1650, "algebra::matrix_weighted::impl::values", (("shared", 581),), fields),
        (1651, residual, (583,), 592),
        (1652, append, (transcript, label, ("shared", (3, 26))), ()),
        (1653, "core::result::impl::map_err", (399, ("function", 1654)), 592),
        (1654, convert, (372,), 183),
        (1768, residual, (583,), 646),
        (2392, vec + "index", (("shared", 639), "Usize"), ("shared", 581)),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "point signature", name)


def check_switch_claims(c):
    # The single switch packages two query/value pairs. The batch path
    # constructs the same prefix and converts the assembly error in the caller.
    for i, item in [(23, 24), (55, "Usize"), (170, 171)]:
        vec = c.types[i]
        require(vec["def_id"] == i and roster_kind(c, abi.vector_element(c, vec)) == item,
                "claim vector", i)
    base = "snarks::packed_key_switch::canonical::protocol::"
    result = "core::result::Result"
    abi.check_layout(c, {
        651: (base + "verify_batch_virtual_fused_gkr_inner::closure#5", ()),
    }, {
        213: (result, (("Ok", 170), ("Err", ()))),
        608: ("core::ops::control_flow::ControlFlow", (("Continue", 170), ("Break", 583))),
        609: (result, (("Ok", 170), ("Err", 183))),
    }, roster_kind)

    def view(elt):
        return "shared", ("slice", elt)

    size = "Usize"
    key = (size, size, 148)
    for i, name, inputs, output in [
        (169, "alloc::vec::impl::deref", (("shared", 23),), view(24)),
        (192, "snarks::virtual_schedule::assemble",
         (size, "Bool", size, size, size, size, 148, view(24), view(25), 149, view(25), 170, 170), 213),
        (980, base + "query_values", (149, ("shared", 25)), (149, 25)),
        (981, base + "query_values", (149, ("shared", 26)), (149, 26)),
        (982, base + "build_role2_virtual_stage_claims",
         (size, size, size, (149, 25), (148, 24), (55, 148, 24), (149, 26)), 609),
        (983, "core::result::impl::branch", (609,), 608),
        (1094, base + "key_inputs", key + (view(25),), 170),
        (1095, "alloc::vec::impl::deref", (("shared", 357),), view(83)),
        (1096, base + "key_outputs", key + (view(83),), 170),
        (1097, "core::result::impl::map_err", (213, 651), 609),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(roster_kind(c, x) for x in sig["inputs"]) == inputs and
                roster_kind(c, sig["output"]) == output, "switch claim signature", name)


def check_extraction(c):
    # The direct path and each batch callback consume one ZeroSubclaim and
    # return its query. Keep the factor and terminal error types distinct.
    base = "snarks::packed_key_switch::"
    protocol = base + "canonical::protocol::"
    zero = "sumcheck::packed_zero::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    size = "Usize"
    terms = c.types[269]
    require(terms["def_id"] == 269 and
            roster_kind(c, abi.vector_element(c, terms)) == (5, 55), "extraction terms")
    abi.check_layout(c, {
        83: (protocol + "Extraction", (("zero", 192), ("value", 26), ("opening", ()))),
        153: ("sumcheck::packed::PackedShape", (
            ("num_vars", size), ("width", size), ("num_factors", size), ("terms", 269))),
        192: (zero + "ZeroProof", (("first", 25), ("rest", 358))),
        333: (zero + "ZeroSubclaim", (("query", 149), ("expected", 26), ("equality", 26))),
        358: ("sumcheck::packed::PackedProof", (("rounds", 25),)),
        541: (zero + "verify::closure", ()),
        650: (protocol + "verify_batch_virtual_fused_gkr_inner::closure#4", ((None, ("mutable", 39)),)),
    }, {
        204: ("sumcheck::error::Error", (("Reject", 359), ("RNGError", None))),
        359: ("core::option::Option", (("None", None), ("Some", 32))),
        336: (result, (("Ok", 333), ("Err", 204))),
        339: (result, (("Ok", ()), ("Err", 204))),
        604: (flow, (("Continue", 333), ("Break", 583))),
        605: (result, (("Ok", 333), ("Err", 183))),
        606: (flow, (("Continue", 25), ("Break", 583))),
        607: (result, (("Ok", 25), ("Err", 183))),
    }, point_kind)

    def view(elt):
        return "shared", ("slice", elt)

    vec = "alloc::vec::impl::"
    branch = "core::result::impl::branch"
    mapped = "core::result::impl::map_err"
    args = (("mutable", 39), ("shared", 153), ("shared", 192))
    batch = ("shared", (153, ("shared", 243), ("shared", (25, 25, 26, 639))))
    for i, name, inputs, output in [
        (326, vec + "index", (("shared", 26), size), ("shared", 5)),
        (409, zero + "verify", args, 336),
        (413, vec + "deref", (("shared", 149),), view(150)),
        (416, zero + "impl::check", (("shared", 333), ("shared", 153), view(26)), 339),
        (844, zero + "verify_with_rounds", args + (541,), 336),
        (945, branch, (182,), 585),
        (973, base + "extraction_shape_dimensions", (size, size), 153),
        (974, mapped, (336, ("function", 975)), 605),
        (975, base + "convert", (204,), 183),
        (976, branch, (605,), 604),
        (977, protocol + "checked::factors",
         (("shared", 243), size, size, view(5), view(5), 5, view(150), view(5)), 607),
        (978, branch, (607,), 606),
        (979, mapped, (339, ("function", 975)), 182),
        (1093, "snarks::virtual_queries::visit_gates",
         (size, batch, ("shared", 357), ("mutable", 650)), 646),
        (1754, protocol + "verify_batch_virtual_fused_gkr_inner::impl::call_mut",
         (("mutable", 650), (size, batch, ("shared", 357))), 592),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "extraction signature", name)


def zero_kind(c, ty):
    # FnMut takes a tuple containing a mutable transcript. Keep the nested
    # borrow mode and distinguish the borrowed error diagnostic from bytes.
    t = c.resolve(ty)
    if t.get("Adt", {}).get("id") == "Tuple":
        return tuple(zero_kind(c, x) for x in t["Adt"]["generics"]["types"])
    if "Ref" in t:
        _, target, mode = t["Ref"]
        if c.resolve(target).get("Adt", {}).get("id") == {"Builtin": "Str"}:
            require(mode == "Shared", "ZeroCheck diagnostic")
            return "&str"
    return point_kind(c, ty)


def check_zero(c):
    """Pin the atomic ZeroCheck and packed verification operations used by the reader."""
    packed = "sumcheck::packed::"
    zero = "sumcheck::packed_zero::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    size = "Usize"
    triple = (150, 26, 26)
    abi.check_layout(c, {
        804: (packed + "PackedSubclaim", (("query", 149), ("expected", 26))),
        807: (zero + "verify_with_rounds::closure", ((None, ("mutable", 541)),)),
    }, {
        361: (result, (("Ok", 37), ("Err", 204))),
        362: (flow, (("Continue", ()), ("Break", 361))),
        491: (result, (("Ok", size), ("Err", 204))),
        693: (flow, (("Continue", size), ("Break", 361))),
        802: (flow, (("Continue", triple), ("Break", 361))),
        803: (result, (("Ok", triple), ("Err", 204))),
        805: (flow, (("Continue", 804), ("Break", 361))),
        806: (result, (("Ok", 804), ("Err", 204))),
        978: (flow, (("Continue", 150), ("Break", 361))),
        979: (result, (("Ok", 150), ("Err", 204))),
    }, zero_kind)
    # The singleton query moves through Box<MaybeUninit<[MatrixPair; 1]>>.
    # Check every opaque wrapper whose projected fields occur in the store.
    singleton = ("array", 150, 1)
    for i, name, params in [
        (808, "alloc::boxed::Box", (809, 19)),
        (809, "core::mem::maybe_uninit::MaybeUninit", (singleton,)),
        (811, "core::ptr::unique::Unique", (809,)),
        (813, "core::mem::manually_drop::ManuallyDrop", (singleton,)),
        (814, "core::mem::maybe_dangling::MaybeDangling", (singleton,)),
    ]:
        decl = c.types[i]
        require(decl["def_id"] == i and path(decl) == name and decl["kind"] == "Opaque" and
                tuple(zero_kind(c, x) for x in args(decl)["types"]) == params,
                "ZeroCheck query box", i)
    require(c.types[19]["def_id"] == 19 and path(c.types[19]) == "alloc::alloc::Global",
            "ZeroCheck allocator")
    for i, params in [(541, (5,)), (807, (5, 541))]:
        require(tuple(zero_kind(c, x) for x in args(c.types[i])["types"]) == params,
                "ZeroCheck callback", i)

    def view(elt):
        return "shared", ("slice", elt)

    num = "core::num::impl::"
    vec = "alloc::vec::impl::"
    field = "algebra::goldilocks::impl::"
    transcript = "helper::transcript::impl::"
    send = transcript + "append_message"
    branch = "core::result::impl::branch"
    residual = "core::result::impl::from_residual"
    tx = ("mutable", 39)
    shape = ("shared", 153)
    label = view("U8")
    callback = tx, size, ("shared", 150)
    fields, rows = view(5), view(26)
    for i, name, inputs, output in [
        (227, num + "checked_mul", (size, size), 169),
        (236, "core::slice::impl::len", (fields,), size),
        (323, field + "add", (5, 5), 5),
        (485, vec + "push", (("mutable", 25), 26), ()),
        (488, "core::slice::impl::len", (rows,), size),
        (494, branch, (339,), 362),
        (532, vec + "with_capacity", (size,), 25),
        (741, packed + "impl::validate", (shape,), 491),
        (762, num + "checked_add", (size, size), 169),
        (858, packed + "reject", ("&str",), 204),
        (1178, field + "eq", (("shared", 5), ("shared", 5)), "Bool"),
        (1256, branch, (491,), 693),
        (1257, residual, (361,), 491),
        (1437, zero + "verify::impl::call_mut", (("mutable", 541), callback), 339),
        (1438, zero + "bind", (tx, shape), 491),
        (1439, residual, (361,), 336),
        (1440, zero + "check_first", (shape, size, rows), 339),
        (1441, zero + "sample_points", (tx, shape), 25),
        (1442, zero + "reduce", (tx, shape, rows), 803),
        (1443, branch, (803,), 802),
        (1444, zero + "reduced_shape", (shape,), 153),
        (1445, packed + "verify_with_rounds", (tx, shape, fields, ("shared", 358), 807), 806),
        (1446, branch, (806,), 805),
        (1447, zero + "evaluate_public_equality", (size, rows, fields, view(150)), 26),
        (1448, "alloc::boxed::impl::new_uninit", (), 808),
        (1449, "alloc::boxed::box_assume_init_into_vec_unsafe", (808,), 149),
        (1450, vec + "extend", (("mutable", 149), 149), ()),
        (2041, zero + "verify_with_rounds::impl::call_mut", (("mutable", 807), callback), 339),
        (2042, send, (tx, label, shape), ()),
        (2043, packed + "proof_dimensions", (size, size, rows), "Bool"),
        (2045, transcript + "uses_atomic_zerocheck", (("shared", 39),), "Bool"),
        (2046, "core::option::impl::expect", (169, "&str"), size),
        (2047, zero + "equality_rows", (fields, size, size), 25),
        (2048, send, (tx, label, ("shared", rows)), ()),
        (2049, zero + "first_challenges", (tx, size, "Bool"), (26, 26)),
        (2050, "core::result::impl::map_err", (402, ("function", 2051)), 979),
        (2051, packed + "shape_error", (372,), 204),
        (2052, branch, (979,), 978),
        (2053, residual, (361,), 803),
        (2054, zero + "first_claim", (size, rows, fields, fields), 26),
        (2058, residual, (361,), 806),
        (2059, packed + "bind", (tx, shape, fields), 339),
        (2060, packed + "verify_rounds", (tx, size, 26, rows, 807), 806),
        (2538, send, (tx, label, ("shared", fields)), ()),
        (2584, zero + "coin_row", (fields, size, size), 26),
        (2589, packed + "check_round", (size, fields, fields), 339),
        (2590, send, (tx, label, ("shared", 26)), ()),
        (2591, packed + "round_values", (fields, fields), 26),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(zero_kind(c, x) for x in sig["inputs"]) == inputs and
                zero_kind(c, sig["output"]) == output, "ZeroCheck signature", name)


def check_folded(c):
    """Pin the degree-six weight generator and the folded product verifier for both roles."""
    protocol = "snarks::packed_key_switch::canonical::protocol::"
    folded = protocol + "folded::"
    checks = c.types[191]
    require(checks["def_id"] == 191 and abi.declaration(c, abi.vector_element(c, checks)) == 192,
            "folded zero proofs")
    abi.check_layout(c, {
        185: (protocol + "SharedKeyFoldedRelationProof", (
            ("checks", 191), ("key_values", 24), ("gate_coeff_ntt_values", 23))),
    }, {
        203: ("core::result::Result", (("Ok", 148), ("Err", 204))),
        360: ("core::ops::control_flow::ControlFlow", (("Continue", 333), ("Break", 361))),
    }, point_kind)

    size = "Usize"
    tx = ("mutable", 39)
    backend = ("shared", 1)
    proof = ("shared", 185)
    result = "core::result::impl::"
    for i, name, inputs, output in [
        (110, "snarks::packed_pbs::canonical::shape", (size, size, size), 153),
        (162, folded + "fold_weights", (tx, size, size, "Bool"), 25),
        (179, folded + "verify_shared",
         (tx, backend, ("shared", 153), proof, ("shared", ("slice", 26)), size), 203),
        (321, "algebra::goldilocks::impl::one", (), 5),
        (483, "alloc::vec::impl::new", (), 25),
        (484, folded + "powers", (5, size), 26),
        (490, "alloc::vec::impl::index", (("shared", 191), size), ("shared", 192)),
        (491, result + "branch", (336,), 360),
        (492, result + "from_residual", (361,), 203),
        (493, folded + "factors", (backend, size, proof, ("shared", ("slice", 5)), size, size), 25),
        (965, "snarks::packed_key_switch::product_shape_dimensions", (size, size, size), 153),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "folded signature", name)


def check_direct(c):
    """Pin both direct product paths, their zero-proof projection and the returned claims."""
    pbs = "snarks::packed_pbs::"
    key = "snarks::packed_key_switch::"
    relation = "snarks::packed_relation::"
    flow = "core::ops::control_flow::ControlFlow"
    result = "core::result::Result"
    claim = (148, 24)
    abi.check_layout(c, {
        30: (pbs + "canonical::VirtualGkrPayload", (
            ("protocol_version", "U32"), ("coefficients", 77), ("input_accumulator", 70),
            ("final_accumulator", 26), ("hadamard", 78), ("decomposition", 79), ("accumulator", 80),
            ("monomial", 81), ("role0_opening", 8), ("key_switch", 82))),
        78: (relation + "BatchedCanonicalRelationProof", (("zero", 192), ("values", 25), ("opening", ()))),
        82: (key + "canonical::protocol::VirtualDeferredBackendProof", (
            ("coefficients", 77), ("input_digit_evals", 25), ("product", 78), ("decomposition", 79),
            ("extraction", 83), ("role2_opening", 8))),
    }, {
        36: (result, (("Ok", 37), ("Err", 10))),
        151: (flow, (("Continue", claim), ("Break", 36))),
        152: (result, (("Ok", claim), ("Err", 10))),
        172: (flow, (("Continue", 170), ("Break", 36))),
        173: (result, (("Ok", 170), ("Err", 10))),
        305: (result, (("Ok", 37), ("Err", 140))),
        308: (result, (("Ok", claim), ("Err", 140))),
        496: (flow, (("Continue", ()), ("Break", 305))),
        497: (result, (("Ok", ()), ("Err", 140))),
        498: (flow, (("Continue", 333), ("Break", 305))),
        499: (result, (("Ok", 333), ("Err", 140))),
        600: (flow, (("Continue", claim), ("Break", 583))),
        601: (result, (("Ok", claim), ("Err", 183))),
    }, point_kind)
    sources = ("shared", ("slice", 136))
    backend = ("shared", 1)
    shape = ("shared", 153)
    proof = ("shared", 78)
    tx = ("mutable", 39)
    op = "core::result::impl::"
    for i, name, inputs, output in [
        (101, pbs + "convert", (140,), 10),
        (111, "alloc::vec::impl::deref", (("shared", 135),), sources),
        (112, pbs + "canonical::stages::impl::verify_hadamard_deferred", (tx, shape, sources, backend, proof), 152),
        (113, op + "branch", (152,), 151),
        (130, "core::option::impl::is_some", (("shared", 169),), "Bool"),
        (131, pbs + "canonical::build_role0_virtual_stage_claims",
         ("Usize",) * 4 + ("Bool", claim, (55, 148, 24), (claim, claim, 149), (claim, claim, claim)), 173),
        (132, op + "branch", (173,), 172),
        (191, "alloc::vec::impl::new", (), 170),
        (358, relation + "verify_deferred_canonical", (tx, shape, sources, proof), 308),
        (359, op + "map_err", (308, ("function", 101)), 152),
        (739, op + "from_residual", (305,), 308),
        (740, relation + "canonical_shape", (shape, backend), 153),
        (743, relation + "convert", (204,), 140),
        (750, relation + "bind_sources", (tx, shape, sources, "Bool"), 497),
        (751, op + "branch", (497,), 496),
        (752, op + "map_err", (336, ("function", 743)), 499),
        (753, op + "branch", (499,), 498),
        (755, op + "map_err", (339, ("function", 743)), 497),
        (757, relation + "single_claim", (149, ("shared", ("slice", 26))), claim),
        (966, op + "map_err", (308, ("function", 967)), 601),
        (967, key + "convert", (140,), 183),
        (968, op + "branch", (601,), 600),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "direct signature", name)


def check_gkr_tree(c):
    """Pin the extension transcript, proof rows and calls for the GKR product tree."""
    lookup = "snarks::packed_extension_lookup::canonical::"
    mult = lookup + "mult_gkr::"
    verifier = mult + "verifier::"
    cubic = lookup + "gkr::"
    transcript = "helper::transcript::"
    ext = "algebra::extension::binomial_extension::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    op = "core::result::impl::"
    vec = "alloc::vec::impl::"
    size = "Usize"
    pair = ("array", 7, 2)
    extension = c.types[7]
    require(extension["def_id"] == 7 and path(extension) == ext + "BinomialExtensionField"
            and extension["kind"] == "Opaque"
            and [point_kind(c, x) for x in args(extension)["types"]] == [5]
            and list(map(constant, args(extension)["const_generics"])) == [6], "GKR extension field")
    child = c.types[560]
    require(child["def_id"] == 560 and path(child) == transcript + "Transcript"
            and [point_kind(c, x) for x in args(child)["types"]] == [7], "GKR child transcript")
    for idx, item in [(27, pair), (28, 7), (441, 72), (442, 443), (518, 28), (667, 668)]:
        decl = c.types[idx]
        require(decl["def_id"] == idx and point_kind(c, abi.vector_element(c, decl)) == item,
                "GKR vector", idx)
    tx = ("mutable", 560)
    label = ("shared", ("slice", "U8"))
    values = ("shared", ("slice", 7))
    pairs = ("shared", ("slice", pair))
    layers = ("shared", ("slice", 443))
    cubics = ("shared", ("slice", 668))
    abi.check_layout(c, {
        245: (mult + "Proof", (("multiplicities", 441), ("top_evals", 27), ("layers", 442),
                               ("source_values", 25), ("source_opening", ()))),
        443: (mult + "LayerProof", (("sumcheck", 667), ("child_evals", 27))),
        668: (cubic + "CubicPoly", (("c0", 7), ("c1", 7), ("c2", 7), ("c3", 7))),
    }, {
        769: (result, (("Ok", (518, 28, 28)), ("Err", 770))),
        770: (verifier + "LayerError", (("Shape", None), ("Recurrence", None), ("Terminal", None))),
        771: ("core::option::Option", (("None", None), ("Some", (7, values, values)))),
        772: (flow, (("Continue", (518, 28, 28)), ("Break", 520))),
        773: (result, (("Ok", (518, 28, 28)), ("Err", 318))),
        963: (flow, (("Continue", (28, 28, 28)), ("Break", 964))),
        964: (result, (("Ok", 37), ("Err", 770))),
        965: (result, (("Ok", (28, 28, 28)), ("Err", 770))),
        1118: (flow, (("Continue", (28, 7)), ("Break", 964))),
        1119: (result, (("Ok", (28, 7)), ("Err", 770))),
    }, point_kind)
    for i, name, inputs, output in [
        (234, ext + "impl::mul", (7, 7), 7),
        (509, vec + "deref", (("shared", 28),), values),
        (897, vec + "len", (("shared", 27),), size),
        (906, transcript + "impl::get_challenge", (tx, label), 7),
        (910, vec + "deref", (("shared", 27),), pairs),
        (921, "core::cmp::PartialEq::ne", (("shared", 7), ("shared", 7)), "Bool"),
        (1044, "core::slice::impl::len", (values,), size),
        (1045, vec + "with_capacity", (size,), 28),
        (1046, vec + "push", (("mutable", 28), 7), ()),
        (1355, verifier + "begin_tree", (tx, pairs), (28, 28)),
        (1356, vec + "deref", (("shared", 442),), layers),
        (1357, verifier + "verify_layers", (tx, layers, (28, 28), 771), 769),
        (1358, op + "map_err", (769, 774), 773),
        (1359, op + "branch", (773,), 772),
        (1980, transcript + "impl::append_message", (tx, label, ("shared", pairs)), ()),
        (1981, verifier + "coordinate", (7, values), 28),
        (1982, verifier + "interpolate", (pairs, 7), 28),
        (1983, "core::slice::impl::len", (layers,), size),
        (1984, vec + "with_capacity", (size,), 518),
        (1985, verifier + "transition", (tx, size, ("shared", 443), values, values, 771), 965),
        (1986, op + "branch", (965,), 963),
        (1987, op + "from_residual", (964,), 769),
        (1988, vec + "push", (("mutable", 518), 28), ()),
        (2552, vec + "len", (("shared", 667),), size),
        (2553, verifier + "combine_values", (values, 7), (28, 7)),
        (2554, vec + "deref", (("shared", 667),), cubics),
        (2555, verifier + "cubic_rounds", (tx, size, cubics, 7), 1119),
        (2556, op + "branch", (1119,), 1118),
        (2557, op + "from_residual", (964,), 965),
        (2558, verifier + "equality", (values, values), 7),
        (2559, verifier + "combine_products", (values, pairs), 7),
        (2560, transcript + "impl::append_message", (tx, label, ("shared", ("U64", ("shared", 27)))), ()),
        (2928, "core::slice::impl::len", (cubics,), size),
        (2929, cubic + "impl::boolean_sum", (("shared", 668),), 7),
        (2930, transcript + "impl::append_message",
         (tx, label, ("shared", ("U64", "U64", ("shared", 668)))), ()),
        (2931, cubic + "impl::eval", (("shared", 668), 7), 7),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "GKR tree signature", name)


def check_gkr_products(c):
    """Pin the request and ticket representations used by the top-product loops."""
    lookup = "snarks::packed_extension_lookup::"
    mult = lookup + "canonical::mult_gkr::"
    verifier = mult + "verifier::"
    config = "snarks::packed_tuple_lookup::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    op = "core::result::impl::"
    vec = "alloc::vec::impl::"
    size = "Usize"
    ticket = (size, 764)
    for idx, item in [(72, "U32"), (309, 310), (763, ticket)]:
        decl = c.types[idx]
        require(decl["def_id"] == idx and point_kind(c, abi.vector_element(c, decl)) == item,
                "GKR product vector", idx)
    tx = ("mutable", 560)
    label = ("shared", ("slice", "U8"))
    requests = ("shared", ("slice", 310))
    counts = ("shared", ("slice", "U32"))
    mults = ("shared", ("slice", 72))
    table = ("shared", ("slice", 26))
    values = ("shared", ("slice", 7))
    pairs = ("shared", ("slice", ("array", 7, 2)))
    cfg = ("shared", 500)
    abi.check_layout(c, {
        310: (lookup + "deferred::Request", (("config", 500), ("source_slots", 55))),
        500: (config + "Config", (("logical_len", size), ("table", 25), ("repetitions", size))),
        764: (verifier + "Coin", (("powers", 28), ("r", 7))),
    }, {
        355: (result, (("Ok", 37), ("Err", ()))),
        520: (result, (("Ok", 37), ("Err", 318))),
        750: (flow, (("Continue", 309), ("Break", 520))),
        751: (result, (("Ok", 309), ("Err", 318))),
        765: (flow, (("Continue", 763), ("Break", 520))),
        766: (result, (("Ok", 763), ("Err", 318))),
        767: (result, (("Ok", 763), ("Err", ()))),
        962: (flow, (("Continue", 763), ("Break", 355))),
    }, point_kind)
    for i, name, inputs, output in [
        (433, vec + "deref", (("shared", 72),), counts),
        (1328, mult + "canonical_requests", (requests, ("shared", 1)), 751),
        (1330, op + "branch", (751,), 750),
        (1331, vec + "as_slice", (("shared", 309),), requests),
        (1335, "core::slice::impl::len", (requests,), size),
        (1343, vec + "len", (("shared", 442),), size),
        (1345, config + "impl::num_columns", (cfg,), size),
        (1349, vec + "deref", (("shared", 441),), mults),
        (1350, verifier + "correct_totals", (requests, mults, "U64"), "Bool"),
        (1351, mult + "child_mult", (("mutable", 39), mults), 560),
        (1352, verifier + "top_products", (tx, requests, mults, pairs), 767),
        (1353, op + "map_err", (767, 768), 766),
        (1354, op + "branch", (766,), 765),
        (1536, "core::slice::impl::len", (pairs,), size),
        (1711, mult + "canonical_requests", (requests, ("shared", 628)), 751),
        (1715, op + "map_err", (767, 919), 766),
        (1965, config + "impl::table", (cfg,), table),
        (1974, vec + "with_capacity", (size,), 763),
        (1975, "helper::transcript::impl::append_message", (tx, label, ("shared", size)), ()),
        (1976, verifier + "repeated_products", (tx, size, cfg, counts, pairs, 763), 767),
        (1977, op + "branch", (767,), 962),
        (1978, op + "from_residual", (355,), 767),
        (2514, config + "impl::repetitions", (cfg,), size),
        (2543, lookup + "tuple_draw", (tx, size, table), (28, 28, 7)),
        (2544, vec + "len", (("shared", 763),), size),
        (2545, verifier + "product", (values, 7, counts), 7),
        (2546, vec + "push", (("mutable", 763), ticket), ()),
        (2923, lookup + "tuple_powers", (size, 7), 28),
        (2924, lookup + "tuple_values", (table, values), 28),
        (2925, lookup + "tuple_rejected", (values, 7), "Bool"),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "GKR product signature", name)


def check_gkr_preflight(c):
    """Pin both registry types, the request geometry and the integer budget path."""
    lookup = "snarks::packed_extension_lookup::canonical::"
    mult = lookup + "mult_gkr::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    option = "core::option::Option"
    op = "core::result::impl::"
    opt = "core::option::impl::"
    num = "core::num::impl::"
    vec = "alloc::vec::impl::"
    sl = "core::slice::impl::"
    size = "Usize"
    pair = (size, size)
    triple = (size, size, size)
    tx = ("mutable", 39)
    cfg = ("shared", 500)
    requests = ("shared", ("slice", 310))
    forms = ("shared", ("slice", 312))
    values = ("shared", ("slice", 7))
    label = ("shared", ("slice", "U8"))
    slots = ("shared", ("slice", size))
    decomposition = "snarks::packed_decomposition::canonical::gkr::"
    direct = ("shared", ("slice", 136))
    roots = ("shared", ("slice", 70))
    base = ("shared", 1)
    prefix = (tx, ("shared", 122), base, base)
    for idx, item in [(311, 312), (501, (5, size)), (510, (3, ("shared", 70))),
                      (631, 632), (762, "Bool")]:
        decl = c.types[idx]
        require(decl["def_id"] == idx and point_kind(c, abi.vector_element(c, decl)) == item,
                "GKR preflight vector", idx)
    abi.check_layout(c, {
        79: (decomposition + "VirtualMultProof", (("borrow_commitments", 77), ("comparisons", 245))),
        122: ("snarks::packed_decomposition::Config",
              (("basis_bits", "U32"), ("logical_len", size), ("repetitions", size))),
        313: (lookup + "gkr::VirtualLinear", (("constant", 5), ("terms", 501))),
        627: (mult + "verify_stacked_virtual::closure", ()),
        628: (mult + "StackedVirtualPcs", (("base", ("shared", 1)), ("num_vars", size), ("width", size))),
        632: ("snarks::packed_oracle::CanonicalVerifierOracle",
              (("parameters", ("shared", 628)), ("commitment", ("shared", 70)))),
    }, {
        156: (result, (("Ok", (55, 148, 24)), ("Err", 128))),
        312: (option, (("None", None), ("Some", 313))),
        314: (flow, (("Continue", (309, 311)), ("Break", 289))),
        315: (result, (("Ok", (309, 311)), ("Err", 128))),
        504: (option, (("None", None), ("Some", "U32"))),
        507: (result, (("Ok", "U32"), ("Err", 478))),
        513: (result, (("Ok", 510), ("Err", 121))),
        521: (result, (("Ok", (518, 28, (55, 148, 24))), ("Err", 318))),
        522: (option, (("None", None), ("Some", (3, values, values)))),
        625: (flow, (("Continue", "U32"), ("Break", 520))),
        626: (result, (("Ok", "U32"), ("Err", 318))),
        629: (flow, (("Continue", 3), ("Break", 520))),
        630: (result, (("Ok", 3), ("Err", 318))),
        760: (flow, (("Continue", triple), ("Break", 520))),
        761: (result, (("Ok", triple), ("Err", 318))),
        1115: (option, (("None", None), ("Some", pair))),
        1116: (flow, (("Continue", pair), ("Break", 520))),
        1117: (result, (("Ok", pair), ("Err", 318))),
        1191: (flow, (("Continue", size), ("Break", 520))),
        1192: (result, (("Ok", size), ("Err", 318))),
        1196: (flow, (("Continue", 510), ("Break", 520))),
        1197: (result, (("Ok", 510), ("Err", 318))),
    }, point_kind)
    methods = [
        (114, decomposition + "registry::digit_oracles", (base, roots, size, "Bool"), (135, 135)),
        (115, decomposition + "verify_pair_virtual_deferred",
         prefix + (("array", direct, 2), ("shared", 79)), 156),
        (319, num + "checked_shl", (size, "U32"), 169),
        (369, decomposition + "registry::ordered_sources", (direct, direct, base, roots), 135),
        (370, decomposition + "registry::virtual_requests",
         (("shared", 122), "Bool", "Bool"), 315),
        (371, op + "branch", (315,), 314),
        (372, vec + "deref", (("shared", 309),), requests),
        (373, vec + "deref", (("shared", 311),), forms),
        (374, mult + "verify_deferred_with_virtual",
         (tx, ("shared", 1), ("shared", ("slice", 136)), requests, forms, ("shared", 245)), 317),
        (506, mult + "verify_stacked_virtual",
         (tx, ("shared", 1), size, size, requests, forms, ("shared", 245)), 367),
        (378, num + "is_power_of_two", (size,), "Bool"),
        (442, num + "next_power_of_two", (size,), size),
        (500, num + "saturating_sub", (size, size), size),
        (501, num + "ilog2", (size,), "U32"),
        (759, num + "checked_ilog2", (size,), 504),
        (764, "core::convert::num::ptr_try_from_impls::impl::try_from", (size,), 507),
        (865, vec + "deref", (("shared", 55),), slots),
        (969, decomposition + "verify_single_virtual_deferred", prefix + (direct, ("shared", 79)), 156),
        (1034, opt + "ok_or_else", (504, 627), 626),
        (1035, op + "branch", (626,), 625),
        (1037, mult + "impl::context", (("shared", 628),), 630),
        (1038, op + "branch", (630,), 629),
        (1039, mult + "stacked_virtual_slot_commitments", (("shared", 3), size), 77),
        (1040, mult + "stacked_oracles", (("shared", 628), ("shared", ("slice", 70))), 631),
        (1041, vec + "deref", (("shared", 631),), ("shared", ("slice", 632))),
        (1336, op + "branch", (761,), 760),
        (1338, sl + "iter", (requests,), 702),
        (1341, mult + "used_slots", (size, requests, forms), 762),
        (1701, op + "map_err", (279, ("function", 1368)), 630),
        (1721, mult + "impl::num_vars", (("shared", 628),), size),
        (1946, sl + "is_empty", (requests,), "Bool"),
        (1949, "helper::transcript::impl::append_message", (tx, label, ("shared", requests)), ()),
        (2376, op + "map_err", (630, ("function", 1724)), 630),
        (2513, "snarks::packed_tuple_lookup::impl::logical_len", (cfg,), size),
        (2524, opt + "unwrap", (1115,), pair),
        (2527, op + "branch", (1117,), 1116),
        (2528, op + "from_residual", (520,), 761),
        (2903, opt + "ok_or_else", (169, 1193), 1192),
        (2904, op + "branch", (1192,), 1191),
        (2905, op + "from_residual", (520,), 1117),
        (2906, op + "map_err", (507, ("function", 2907)), 626),
        (2908, opt + "ok_or_else", (169, 1194), 1192),
        (2910, op + "map_err", (513, ("function", 1368)), 1197),
        (2911, op + "branch", (1197,), 1196),
        (2912, "helper::transcript::impl::append_message", (tx, label, ("shared", (cfg, size, 3, 510))), ()),
        (3135, mult + "impl::width", (("shared", 628),), size),
        (3137, opt + "ok_or_else", (169, 1241), 1192),
        (3138, opt + "ok_or_else", (169, 1242), 1192),
        (3141, op + "map_err", (1197, ("function", 1724)), 1197),
    ]
    for stacked in (False, True):
        params = ("shared", 628 if stacked else 1)
        source = 632 if stacked else 136
        sources = ("shared", ("slice", source))
        ref = ("shared", source)
        iterator = 923 if stacked else 494
        first, some, call, branch = (1708, 916, 915, 914) if stacked else (1325, 701, 753, 752)
        abi.check_layout(c, {}, {
            some: (option, (("None", None), ("Some", ref))),
            call: (result, (("Ok", ref), ("Err", 318))),
            branch: (flow, (("Continue", ref), ("Break", 520))),
        }, point_kind)
        algebra = (tx, params, sources, requests)
        methods.extend([
            (first, sl + "first", (sources,), some),
            (first + 1, opt + "ok_or_else", (some, 917 if stacked else 754), call),
            (first + 2, op + "branch", (call,), branch),
            (1713 if stacked else 399, sl + "len", (sources,), size),
            (2368 if stacked else 736, sl + "is_empty", (sources,), "Bool"),
            (2370 if stacked else 746, sl + "iter", (sources,), iterator),
            (3140 if stacked else 770, "snarks::packed_oracle::oracle_contexts",
             (sources,), 1197 if stacked else 513),
            (1042 if stacked else 792, mult + "verify_inner_algebra",
             algebra + (forms, ("shared", 245), 522), 521),
            (1712 if stacked else 1334, mult + "preflight", algebra, 761),
            (2372 if stacked else 1950, mult + "issue_requests", algebra, 761),
            (2845 if stacked else 2525, mult + "ordinal_sources", (sources, slots), 631 if stacked else 135),
            (2846 if stacked else 2526, lookup + "bind", (tx, cfg, params, sources), 1117),
        ])
    for i, kind, closure in [(1947, 702, 952), (1948, 494, 953), (2369, 702, 1086),
                             (2371, 923, 1087), (2909, 494, 1195), (3139, 923, 1243)]:
        methods.append((i, "core::slice::iter::impl::any", (("mutable", kind), closure), "Bool"))
    for i, name, inputs, output in methods:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "GKR preflight signature", i, name)


def check_gkr_leaf(c):
    """Pin the final layer handoff, scalar query, source projection and claims."""
    lookup = "snarks::packed_extension_lookup::"
    mult = lookup + "canonical::mult_gkr::"
    verifier = mult + "verifier::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    op = "core::result::impl::"
    vec = "alloc::vec::impl::"
    claims = (55, 148, 24)
    size = "Usize"
    values = ("shared", ("slice", 7))
    columns = ("shared", ("slice", 26))
    tickets = ("shared", ("slice", (size, 764)))
    query = ("shared", ("slice", 150))
    mask = ("shared", ("slice", "Bool"))
    abi.check_layout(c, {
        368: ("algebra::matrix_weighted::BroadcastQuery", (("query", 149), ("post_matrix", 376))),
        774: (mult + "verify_inner_algebra::closure#3", ()),
        920: (mult + "verify_inner_algebra::closure#3", ()),
    }, {
        317: (result, (("Ok", claims), ("Err", 318))),
        367: (result, (("Ok", 28), ("Err", 318))),
        371: (result, (("Ok", 368), ("Err", 372))),
        376: ("core::option::Option", (("None", None), ("Some", 268))),
        781: (flow, (("Continue", 368), ("Break", 520))),
        782: (result, (("Ok", 368), ("Err", 318))),
        783: (flow, (("Continue", 28), ("Break", 520))),
        784: (result, (("Ok", 28), ("Err", 372))),
        785: (flow, (("Continue", 55), ("Break", 520))),
        786: (result, (("Ok", 55), ("Err", 318))),
        787: (flow, (("Continue", claims), ("Break", 520))),
    }, point_kind)
    methods = [
        (513, "snarks::packed_extension::scalar_query", (size, size, values), 371),
        (625, vec + "index", (("shared", 55), size), ("shared", size)),
        (1329, op + "from_residual", (520,), 521),
        (1365, op + "map_err", (371, ("function", 1366)), 782),
        (1366, lookup + "convert", (372,), 318),
        (1369, op + "branch", (782,), 781),
        (1371, vec + "index", (("shared", 762), size), ("shared", "Bool")),
        (1372, verifier + "project_terminal", (("shared", 368), size, columns), 784),
        (1373, op + "map_err", (784, ("function", 1366)), 367),
        (1374, op + "branch", (367,), 783),
        (1376, vec + "deref", (("shared", 763),), tickets),
        (1377, verifier + "terminal", (("shared", ("slice", 310)), ("shared", ("slice", 312)),
                                       tickets, values, values), "Bool"),
        (1378, "helper::transcript::impl::append_message",
         (("mutable", 560), ("shared", ("slice", "U8")), ("shared", 25)), ()),
        (1379, lookup + "finish_child", (("mutable", 39), ("mutable", 560)), ()),
        (1380, vec + "deref", (("shared", 762),), mask),
        (1382, op + "branch", (786,), 785),
        (1384, op + "branch", (317,), 787),
        (1716, op + "map_err", (769, 920), 773),
    ]
    for oracle, params, unique, select in [(136, 1, 1381, 1383), (632, 628, 1726, 1727)]:
        methods.append((unique, mult + "unique_used_sources",
                        (("shared", ("slice", oracle)), mask, columns), 786))
        methods.append((select, mult + "selected_claims",
                        (("shared", params), 55, query, columns), 317))
    for i, name, inputs, output in methods:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "GKR leaf signature", i, name)


def check_gkr_projection(c):
    """Pin the fused point split, scalar-query handoff, comparison and return."""
    base = "snarks::packed_decomposition::"
    gkr = base + "canonical::gkr::"
    projection = gkr + "projection::"
    result = "core::result::Result"
    flow = "core::ops::control_flow::ControlFlow"
    op = "core::result::impl::"
    size = "Usize"
    point = ("shared", ("slice", 7))
    grid = ("shared", ("slice", 25))
    columns = ("shared", ("slice", 26))
    abi.check_layout(c, {
        186: (gkr + "FusedBatchVirtualMultProof", (
            ("borrow_commitments_per_gate", 184), ("comparisons", 245), ("per_gate_evals", 24))),
    }, {
        207: (result, (("Ok", 149), ("Err", 128))),
        289: (result, (("Ok", 37), ("Err", 128))),
        365: (flow, (("Continue", 28), ("Break", 289))),
        366: (result, (("Ok", 28), ("Err", 128))),
        369: (flow, (("Continue", 368), ("Break", 289))),
        370: (result, (("Ok", 368), ("Err", 128))),
        373: (flow, (("Continue", "Bool"), ("Break", 289))),
        374: (result, (("Ok", "Bool"), ("Err", 128))),
        375: (result, (("Ok", "Bool"), ("Err", 372))),
    }, point_kind)
    methods = [
        (376, base + "convert", (318,), 128),
        (499, op + "from_residual", (289,), 207),
        (507, op + "map_err", (367, ("function", 376)), 366),
        (508, op + "branch", (366,), 365),
        (512, projection + "split_point", (point, size, size), (28, 28)),
        (514, op + "map_err", (371, ("function", 515)), 370),
        (515, base + "convert", (372,), 128),
        (516, op + "branch", (370,), 369),
        (517, projection + "matches", (("shared", 368), size, size, point, grid, columns), 375),
        (518, op + "map_err", (375, ("function", 515)), 374),
        (519, op + "branch", (374,), 373),
        (520, "helper::transcript::impl::append_message",
         (("mutable", 39), ("shared", ("slice", "U8")), ("shared", 24)), ()),
    ]
    for i, name, inputs, output in methods:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(point_kind(c, x) for x in sig["inputs"]) == inputs and
                point_kind(c, sig["output"]) == output, "GKR projection signature", i, name)


def check_deferred(c):
    # Charon treats Matrix as opaque. Check its instance here. The source
    # declaration and Serde field order are checked by encoding.py.
    matrix = c.types[268]
    require(matrix["def_id"] == 268 and path(matrix) == "algebra::matrix_weighted::Matrix"
            and matrix["kind"] == "Opaque"
            and [abi.declaration(c, ty) for ty in args(matrix)["types"]] == [5],
            "deferred query matrix")
    transcript = c.types[39]
    require(transcript["def_id"] == 39 and path(transcript) == "helper::transcript::Transcript",
            "deferred transcript")
    roots = ("shared", ("slice", ("shared", 70)))
    stages = ("shared", ("slice", 171))
    layouts = ("shared", ("slice", 176))
    payload = (roots, stages, layouts)
    abi.check_layout(c, {}, {
        180: ("core::result::Result", (("Ok", payload), ("Err", ()))),
        353: ("core::option::Option", (("None", None), ("Some", layouts))),
    }, roster_kind)
    scalar = ("Usize",) * 5 + ("Bool",) * 3 + ("Usize",)
    for i, name, inputs, output in [
        (142, "snarks::virtual_schedule::checked", scalar + payload, 180),
        (129, abi.WHIR + "batchfold::projected::impl::lift_logical_rows", (("shared", 1),), 169),
    ]:
        f = c.functions[i]
        sig = f["signature"]
        require(f["def_id"] == i and path(f) == name and not sig["is_unsafe"] and
                tuple(roster_kind(c, x) for x in sig["inputs"]) == inputs and
                abi.declaration(c, sig["output"]) == output, "schedule signature", name)
    base = abi.WHIR + "batchfold::projected::impl::verify_deferred"
    for i, suffix, extra in [(140, "_multi_root", ()),
                             (148, "_multi_root_with_layouts", (layouts,)),
                             (454, "", (353,))]:
        f = c.functions[i]
        sig = f["signature"]
        inputs = sig["inputs"]
        require(f["def_id"] == i and path(f) == base + suffix and not sig["is_unsafe"]
                and len(inputs) == 5 + len(extra)
                and roster_kind(c, inputs[0]) == ("shared", 1)
                and abi.declaration(c, borrowed(c, inputs[1], "Mut")) == 39
                and tuple(roster_kind(c, ty) for ty in inputs[2:]) ==
                (roots, stages, *extra, ("shared", 8))
                and abi.declaration(c, sig["output"]) == 120, "deferred signature", i)


def check(c):
    check_parameters(c)
    check_rosters(c)
    check_switch_tables(c)
    check_point(c)
    check_switch_claims(c)
    check_extraction(c)
    check_zero(c)
    check_folded(c)
    check_direct(c)
    check_gkr_tree(c)
    check_gkr_products(c)
    check_gkr_preflight(c)
    check_gkr_leaf(c)
    check_gkr_projection(c)
    check_deferred(c)
    check_preflight(c)
    check_single_reads(c)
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
