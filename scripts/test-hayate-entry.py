"""Mutations of the public calling convention and proof declaration checks."""

import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust import entry_abi, joint_abi, proof_memory


def record(i):
    return {"Adt": {"id": {"Adt": i}}}


def borrow(ty):
    return {"Ref": ["Erased", ty, "Shared"]}


def declaration(i, name, kind):
    return {"def_id": i, "item_meta": {"name": [
        {"Ident": [x, 0]} for x in name.split("::")]}, "kind": kind}


def variant(i, name, ty):
    return {"id": i, "name": name, "fields": [{"ty": ty}],
            "discriminant": {"Scalar": {"Signed": ["Isize", str(i)]}}}


def pair(x, y):
    return {"Adt": {"id": "Tuple", "generics": {"types": [x, y]}}}


def vector(i, ty):
    d = declaration(i, "alloc::vec::Vec", {})
    d["item_meta"]["name"].append({"Instantiated": {
        "skip_binder": {"types": [ty, "alloc::alloc::Global"]}}})
    return d


def setup_types(types, records=entry_abi.SETUP, enums=entry_abi.SETUP_ENUMS, *, gold=2, owned=18):
    types[gold] = declaration(gold, "algebra::goldilocks::Goldilocks", "Opaque")
    types[owned] = declaration(owned, "alloc::string::String", "Opaque")

    def field(x):
        if isinstance(x, int):
            return record(x)
        if x == "&str":
            return {"Ref": ["Static", {"Adt": {"id": {"Builtin": "Str"}}}, "Shared"]}
        if isinstance(x, str):
            return {"Literal": "Bool" if x == "Bool" else {"UInt": x}}
        if x == ():
            return {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        if x[0] == "array":
            n = {"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", str(x[2])]}}}}
            return {"Array": [field(x[1]), n]}
        item = field(x[1])
        # Synthetic setup vectors must stay clear of the pinned Charon declarations.
        idx = len(types) + 10000
        types[idx] = vector(idx, item)
        return record(idx)

    for i, (name, fields) in records.items():
        fields = [{"name": n, "ty": field(t)} for n, t in fields]
        types[i] = declaration(i, name, {"Struct": fields})
    for i, (name, specs) in enums.items():
        variants = []
        for j, (tag, payload) in enumerate(specs):
            v = variant(j, tag, field(payload) if payload is not None else None)
            if payload is None:
                v["fields"] = []
            variants.append(v)
        types[i] = declaration(i, name, {"Enum": variants})


def switch_tables(types, method):
    types[581] = declaration(581, "algebra::matrix_weighted::PackedTable", "Opaque")
    types[581]["item_meta"]["name"].append({"Instantiated": {
        "skip_binder": {"types": [record(5)]}}})
    for i, item in [(24, 25), (25, 26), (149, 150), (184, 77), (357, 83), (639, 581)]:
        types[i] = vector(i, record(item))
    types[37] = declaration(37, "core::convert::Infallible", {"Enum": []})
    types[183] = declaration(183, "snarks::packed_key_switch::Error", {
        "Struct": [{"name": None, "ty": record(32)}]})

    def product(*indices):
        return {"Adt": {"id": "Tuple", "generics": {"types": list(map(record, indices))}}}

    for i, j, payload in [(584, 582, product(26, 26, 5, 581)),
                          (641, 640, product(25, 25, 26, 639)), (182, 585, product()),
                          (587, 586, {"Literal": {"UInt": "Usize"}}), (583, None, record(37))]:
        types[i] = declaration(i, "core::result::Result", {"Enum": [
            variant(0, "Ok", payload), variant(1, "Err", record(183))]})
        if j is not None:
            types[j] = declaration(j, "core::ops::control_flow::ControlFlow", {"Enum": [
                variant(0, "Continue", payload), variant(1, "Break", record(583))]})
    for i, src, dst in [(942, 584, 582), (1076, 641, 640), (948, 587, 586)]:
        method(i, "core::result::impl::branch", [record(src)], record(dst))

    def view(i):
        return borrow({"Slice": record(i)})

    head = [borrow(record(91)), borrow(record(243))]
    grid = borrow({"Slice": view(5)})
    vec = "alloc::vec::impl::"
    usize = {"Literal": {"UInt": "Usize"}}
    for i, typ in [(152, 184), (153, 25), (164, 24), (1074, 357)]:
        method(i, vec + "len", [borrow(record(typ))], usize)
    for i, typ, elem in [(156, 184, 77), (160, 25, 26), (503, 24, 25), (1088, 357, 83)]:
        method(i, vec + "index", [borrow(record(typ)), usize], borrow(record(elem)))
    method(157, "core::iter::traits::collect::impl::into_iter", [record(144)], record(144))
    method(165, vec + "deref", [borrow(record(24))], view(25))
    method(175, vec + "into_iter", [borrow(record(25))], record(198))
    method(178, vec + "deref", [borrow(record(25))], view(26))
    method(1073, "core::slice::impl::len", [grid], usize)
    check = [borrow(record(1)), {"Literal": {"UInt": "U32"}}]
    base = "snarks::packed_key_switch::canonical::protocol::checked::"
    method(941, base + "endpoint", head + [view(5), view(5), record(5)], record(584))
    method(1075, base + "batch", head + [grid, grid, view(5)], record(641))
    method(957, base + "known", check + [borrow(record(581)), view(150), view(26)], record(182))
    method(1085, base + "all_known", check + [view(581), view(149), view(25)], record(182))


def point_loop(types, method, mutable):
    types[148] = vector(148, record(149))
    msg = {"Ref": ["Static", {"Adt": {"id": {"Builtin": "Str"}}}, "Shared"]}
    types[372] = declaration(372, "algebra::matrix_weighted::ShapeError", {
        "Struct": [{"name": None, "ty": msg}]})
    base = "snarks::packed_key_switch::canonical::protocol::"
    types[647] = declaration(647, base + "verify_batch_virtual_fused_gkr_inner::closure#1", {
        "Struct": [{"name": None, "ty": mutable(39)}]})
    for i, ok, err in [(279, 3, 121), (399, 149, 372), (402, 150, 372),
                       (592, 149, 183), (634, 37, 372), (646, 148, 183), (899, 3, 183)]:
        types[i] = declaration(i, "core::result::Result", {"Enum": [
            variant(0, "Ok", record(ok)), variant(1, "Err", record(err))]})
    for i, pair_ty, residual in [(591, 149, 583), (645, 148, 583), (661, 150, 634), (898, 3, 583)]:
        types[i] = declaration(i, "core::ops::control_flow::ControlFlow", {"Enum": [
            variant(0, "Continue", record(pair_ty)), variant(1, "Break", record(residual))]})
    for i, src, dst in [(956, 592, 591), (1082, 646, 645), (1154, 402, 661), (1644, 899, 898)]:
        method(i, "core::result::impl::branch", [record(src)], record(dst))
    usize = {"Literal": {"UInt": "Usize"}}
    unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
    label = borrow({"Slice": {"Literal": {"UInt": "U8"}}})
    fields = borrow({"Slice": record(5)})
    vec = "alloc::vec::impl::"
    method(73, vec + "deref", [borrow(record(26))], fields)
    method(109, entry_abi.WHIR + "batchfold::projected::impl::num_vars", [borrow(record(1))], usize)
    method(287, entry_abi.WHIR + "batchfold::projected::impl::context", [borrow(record(1))], record(279))
    method(324, "alloc::slice::impl::to_vec", [fields], record(26))
    method(325, "pcs::matrix_weighted::backend::CanonicalPcs::normalize_values",
           [borrow(record(1)), record(26)], record(26))
    method(486, "helper::transcript::impl::get_vec_challenge", [mutable(39), label, usize], record(26))
    method(489, vec + "with_capacity", [usize], record(148))
    method(495, vec + "push", [mutable(148), record(149)], unit)
    for i, digits in [(520, 24), (756, 25)]:
        method(i, "helper::transcript::impl::append_message", [mutable(39), label, borrow(record(digits))], unit)
    method(584, "snarks::virtual_queries::point", [mutable(39), usize, usize, label], record(399))
    method(587, "sumcheck::packed::challenge_pair", [fields], record(402))
    method(602, vec + "with_capacity", [usize], record(149))
    method(604, vec + "push", [mutable(149), record(150)], unit)
    method(952, "snarks::packed_key_switch::convert", [record(121)], record(183))
    method(955, base + "virtual_public_input_query",
           [mutable(39), borrow(record(1)), borrow(record(581))], record(592))
    method(1081, "snarks::virtual_queries::visit_gates",
           [usize, borrow(record(1)), borrow(record(639)), mutable(647)], record(646))
    method(1083, vec + "deref", [borrow(record(639))], borrow({"Slice": record(581)}))
    method(1084, vec + "deref", [borrow(record(148))], borrow({"Slice": record(149)}))
    method(1155, "core::result::impl::from_residual", [record(634)], record(399))
    context = {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": 952}}}}}
    method(1643, "core::result::impl::map_err", [record(279), context], record(899))
    method(1650, "algebra::matrix_weighted::impl::values", [borrow(record(581))], fields)
    method(1651, "core::result::impl::from_residual", [record(583)], record(592))
    method(1652, "helper::transcript::impl::append_message",
           [mutable(39), label, borrow(pair(record(3), record(26)))], unit)
    convert = {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": 1654}}}}}
    method(1653, "core::result::impl::map_err", [record(399), convert], record(592))
    method(1654, "snarks::packed_key_switch::convert", [record(372)], record(183))
    method(1768, "core::result::impl::from_residual", [record(583)], record(646))
    method(2392, vec + "index", [borrow(record(639)), usize], borrow(record(581)))


def switch_claims(types, method):
    for i, item in [(23, 24), (170, 171)]:
        types[i] = vector(i, record(item))
    base = "snarks::packed_key_switch::canonical::protocol::"
    types[651] = declaration(651, base + "verify_batch_virtual_fused_gkr_inner::closure#5",
                             {"Struct": []})
    unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
    for i, err in [(213, unit), (609, record(183))]:
        types[i] = declaration(i, "core::result::Result", {"Enum": [
            variant(0, "Ok", record(170)), variant(1, "Err", err)]})
    types[608] = declaration(608, "core::ops::control_flow::ControlFlow", {"Enum": [
        variant(0, "Continue", record(170)), variant(1, "Break", record(583))]})

    def view(i):
        return borrow({"Slice": record(i)})

    usize = {"Literal": {"UInt": "Usize"}}
    for i, src, elt in [(169, 23, 24), (1095, 357, 83)]:
        method(i, "alloc::vec::impl::deref", [borrow(record(src))], view(elt))
    method(192, "snarks::virtual_schedule::assemble",
           [usize, {"Literal": "Bool"}] + [usize] * 4 + [record(148), view(24), view(25),
             record(149), view(25), record(170), record(170)], record(213))
    for i, ty in [(980, 25), (981, 26)]:
        method(i, base + "query_values", [record(149), borrow(record(ty))],
               pair(record(149), record(ty)))
    retained = {"Adt": {"id": "Tuple", "generics": {"types": list(map(record, (55, 148, 24)))}}}
    method(982, base + "build_role2_virtual_stage_claims", [usize] * 3 +
           [pair(record(149), record(25)), pair(record(148), record(24)), retained,
            pair(record(149), record(26))], record(609))
    method(983, "core::result::impl::branch", [record(609)], record(608))
    for i, name, elt in [(1094, "key_inputs", 25), (1096, "key_outputs", 83)]:
        method(i, base + name, [usize, usize, record(148), view(elt)], record(170))
    method(1097, "core::result::impl::map_err", [record(213), record(651)], record(609))


def extraction(types, method, mutable):
    base = "snarks::packed_key_switch::"
    protocol = base + "canonical::protocol::"
    zero = "sumcheck::packed_zero::"
    usize = {"Literal": {"UInt": "Usize"}}

    def product(*args):
        return {"Adt": {"id": "Tuple", "generics": {"types": list(args)}}}

    def layout(i, name, *fields):
        types[i] = declaration(i, name, {"Struct": [{"name": key, "ty": ty} for key, ty in fields]})

    def view(i):
        return borrow({"Slice": record(i)})

    types[269] = vector(269, pair(record(5), record(55)))
    layout(83, protocol + "Extraction", ("zero", record(192)), ("value", record(26)), ("opening", product()))
    layout(153, "sumcheck::packed::PackedShape", ("num_vars", usize), ("width", usize),
           ("num_factors", usize), ("terms", record(269)))
    layout(192, zero + "ZeroProof", ("first", record(25)), ("rest", record(358)))
    layout(333, zero + "ZeroSubclaim", ("query", record(149)), ("expected", record(26)),
           ("equality", record(26)))
    layout(358, "sumcheck::packed::PackedProof", ("rounds", record(25)))
    layout(541, zero + "verify::closure")
    layout(650, protocol + "verify_batch_virtual_fused_gkr_inner::closure#4", (None, mutable(39)))
    types[204] = declaration(204, "sumcheck::error::Error", {"Enum": [
        variant(0, "Reject", record(359)), dict(variant(1, "RNGError", None), fields=[])]})
    types[359] = declaration(359, "core::option::Option", {"Enum": [
        dict(variant(0, "None", None), fields=[]), variant(1, "Some", record(32))]})
    for i, ok, err in [(336, record(333), 204), (339, product(), 204),
                       (605, record(333), 183), (607, record(25), 183)]:
        types[i] = declaration(i, "core::result::Result", {"Enum": [
            variant(0, "Ok", ok), variant(1, "Err", record(err))]})
    for i, ty in [(604, 333), (606, 25)]:
        types[i] = declaration(i, "core::ops::control_flow::ControlFlow", {"Enum": [
            variant(0, "Continue", record(ty)), variant(1, "Break", record(583))]})
    args = [mutable(39), borrow(record(153)), borrow(record(192))]
    method(326, "alloc::vec::impl::index", [borrow(record(26)), usize], borrow(record(5)))
    method(409, zero + "verify", args, record(336))
    method(413, "alloc::vec::impl::deref", [borrow(record(149))], view(150))
    method(416, zero + "impl::check", [borrow(record(333)), borrow(record(153)), view(26)], record(339))
    method(844, zero + "verify_with_rounds", args + [record(541)], record(336))
    for i, src, dst in [(945, 182, 585), (976, 605, 604), (978, 607, 606)]:
        method(i, "core::result::impl::branch", [record(src)], record(dst))
    method(973, base + "extraction_shape_dimensions", [usize, usize], record(153))
    method(975, base + "convert", [record(204)], record(183))
    for i, src, dst in [(974, 336, 605), (979, 339, 182)]:
        convert = {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": 975}}}}}
        method(i, "core::result::impl::map_err", [record(src), convert], record(dst))
    method(977, protocol + "checked::factors",
           [borrow(record(243)), usize, usize, view(5), view(5), record(5), view(150), view(5)], record(607))
    endpoints = product(record(25), record(25), record(26), record(639))
    shared = borrow(product(record(153), borrow(record(243)), borrow(endpoints)))
    data = [usize, shared, borrow(record(357))]
    method(1093, "snarks::virtual_queries::visit_gates", data + [mutable(650)], record(646))
    method(1754, protocol + "verify_batch_virtual_fused_gkr_inner::impl::call_mut",
           [mutable(650), product(*data)], record(592))


def zero_check(types, method, mutable):
    zero = "sumcheck::packed_zero::"
    packed = "sumcheck::packed::"
    unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
    usize = {"Literal": {"UInt": "Usize"}}
    flag = {"Literal": "Bool"}
    diagnostic = borrow({"Adt": {"id": {"Builtin": "Str"}}})
    one = {"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", "1"]}}}}
    singleton = {"Array": [record(150), one]}

    def instance(i, *params):
        types[i]["item_meta"]["name"].append({"Instantiated": {"skip_binder": {"types": list(params)}}})

    def triple(*items):
        return {"Adt": {"id": "Tuple", "generics": {"types": list(items)}}}

    types[804] = declaration(804, packed + "PackedSubclaim", {
        "Struct": [{"name": "query", "ty": record(149)}, {"name": "expected", "ty": record(26)}]})
    types[807] = declaration(807, zero + "verify_with_rounds::closure", {
        "Struct": [{"name": None, "ty": mutable(541)}]})
    instance(541, record(5))
    instance(807, record(5), record(541))
    types[19] = declaration(19, "alloc::alloc::Global", {"Struct": []})
    for i, name, params in [
        (808, "alloc::boxed::Box", (record(809), record(19))),
        (809, "core::mem::maybe_uninit::MaybeUninit", (singleton,)),
        (811, "core::ptr::unique::Unique", (record(809),)),
        (813, "core::mem::manually_drop::ManuallyDrop", (singleton,)),
        (814, "core::mem::maybe_dangling::MaybeDangling", (singleton,)),
    ]:
        types[i] = declaration(i, name, "Opaque")
        instance(i, *params)

    reduction = triple(record(150), record(26), record(26))
    for i, ty in [(361, record(37)), (491, usize), (803, reduction), (806, record(804)), (979, record(150))]:
        types[i] = declaration(i, "core::result::Result", {"Enum": [
            variant(0, "Ok", ty), variant(1, "Err", record(204))]})
    for i, ty in [(362, unit), (693, usize), (802, reduction), (805, record(804)), (978, record(150))]:
        types[i] = declaration(i, "core::ops::control_flow::ControlFlow", {"Enum": [
            variant(0, "Continue", ty), variant(1, "Break", record(361))]})

    fields = borrow({"Slice": record(5)})
    rows = borrow({"Slice": record(26)})
    query = borrow({"Slice": record(150)})
    label = borrow({"Slice": {"Literal": {"UInt": "U8"}}})
    shape = borrow(record(153))
    tx = mutable(39)
    vec = "alloc::vec::impl::"
    transcript = "helper::transcript::impl::"
    convert = {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": 2051}}}}}
    for i, src, dst in [(494, 339, 362), (1256, 491, 693), (1443, 803, 802),
                        (1446, 806, 805), (2052, 979, 978)]:
        method(i, "core::result::impl::branch", [record(src)], record(dst))
    for i, dst in [(1257, 491), (1439, 336), (2053, 803), (2058, 806)]:
        method(i, "core::result::impl::from_residual", [record(361)], record(dst))
    for i, label_type in [(2042, shape), (2048, borrow(rows)), (2538, borrow(fields)), (2590, borrow(record(26)))]:
        method(i, transcript + "append_message", [tx, label, label_type], unit)
    for i, name, closure in [(1437, "verify", 541), (2041, "verify_with_rounds", 807)]:
        method(i, zero + name + "::impl::call_mut",
               [mutable(closure), triple(tx, usize, borrow(record(150)))], record(339))
    method(227, "core::num::impl::checked_mul", [usize, usize], record(169))
    method(236, "core::slice::impl::len", [fields], usize)
    method(323, "algebra::goldilocks::impl::add", [record(5), record(5)], record(5))
    method(485, vec + "push", [mutable(25), record(26)], unit)
    method(488, "core::slice::impl::len", [rows], usize)
    method(532, vec + "with_capacity", [usize], record(25))
    method(741, packed + "impl::validate", [shape], record(491))
    method(762, "core::num::impl::checked_add", [usize, usize], record(169))
    method(858, packed + "reject", [diagnostic], record(204))
    method(1178, "algebra::goldilocks::impl::eq", [borrow(record(5)), borrow(record(5))], flag)
    method(1438, zero + "bind", [tx, shape], record(491))
    method(1440, zero + "check_first", [shape, usize, rows], record(339))
    method(1441, zero + "sample_points", [tx, shape], record(25))
    method(1442, zero + "reduce", [tx, shape, rows], record(803))
    method(1444, zero + "reduced_shape", [shape], record(153))
    method(1445, packed + "verify_with_rounds", [tx, shape, fields, borrow(record(358)), record(807)], record(806))
    method(1447, zero + "evaluate_public_equality", [usize, rows, fields, query], record(26))
    method(1448, "alloc::boxed::impl::new_uninit", [], record(808))
    method(1449, "alloc::boxed::box_assume_init_into_vec_unsafe", [record(808)], record(149))
    method(1450, vec + "extend", [mutable(149), record(149)], unit)
    method(2043, packed + "proof_dimensions", [usize, usize, rows], flag)
    method(2045, transcript + "uses_atomic_zerocheck", [borrow(record(39))], flag)
    method(2046, "core::option::impl::expect", [record(169), diagnostic], usize)
    method(2047, zero + "equality_rows", [fields, usize, usize], record(25))
    method(2049, zero + "first_challenges", [tx, usize, flag], pair(record(26), record(26)))
    method(2050, "core::result::impl::map_err", [record(402), convert], record(979))
    method(2051, packed + "shape_error", [record(372)], record(204))
    method(2054, zero + "first_claim", [usize, rows, fields, fields], record(26))
    method(2059, packed + "bind", [tx, shape, fields], record(339))
    method(2060, packed + "verify_rounds", [tx, usize, record(26), rows, record(807)], record(806))
    method(2584, zero + "coin_row", [fields, usize, usize], record(26))
    method(2589, packed + "check_round", [usize, fields, fields], record(339))
    method(2591, packed + "round_values", [fields, fields], record(26))


def direct_check(types, method, mutable):
    pbs = "snarks::packed_pbs::"
    key = "snarks::packed_key_switch::"
    rel = "snarks::packed_relation::"
    op = "core::result::impl::"

    def tup(*args):
        return {"Adt": {"id": "Tuple", "generics": {"types": list(args)}}}

    def convert(i):
        return {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": i}}}}}

    def structure(i, name, fields):
        types[i] = declaration(i, name, {"Struct": [{"name": n, "ty": record(t) if isinstance(t, int) else t}
                                                    for n, t in fields]})

    structure(30, pbs + "canonical::VirtualGkrPayload", [
        ("protocol_version", {"Literal": {"UInt": "U32"}}), ("coefficients", 77), ("input_accumulator", 70),
        ("final_accumulator", 26), ("hadamard", 78), ("decomposition", 79), ("accumulator", 80),
        ("monomial", 81), ("role0_opening", 8), ("key_switch", 82)])
    structure(78, rel + "BatchedCanonicalRelationProof", [("zero", 192), ("values", 25), ("opening", tup())])
    structure(82, key + "canonical::protocol::VirtualDeferredBackendProof", [
        ("coefficients", 77), ("input_digit_evals", 25), ("product", 78), ("decomposition", 79),
        ("extraction", 83), ("role2_opening", 8)])
    claim = pair(record(148), record(24))
    for i, ok, err in [(36, record(37), 10), (152, claim, 10), (173, record(170), 10),
                       (305, record(37), 140), (308, claim, 140), (497, tup(), 140),
                       (499, record(333), 140), (601, claim, 183)]:
        types[i] = declaration(i, "core::result::Result", {"Enum": [
            variant(0, "Ok", ok), variant(1, "Err", record(err))]})
    for i, good, bad in [(151, claim, 36), (172, record(170), 36), (496, tup(), 305),
                         (498, record(333), 305), (600, claim, 583)]:
        types[i] = declaration(i, "core::ops::control_flow::ControlFlow", {"Enum": [
            variant(0, "Continue", good), variant(1, "Break", record(bad))]})
    size = {"Literal": {"UInt": "Usize"}}
    boolean = {"Literal": "Bool"}
    sources = borrow({"Slice": record(136)})
    backend = borrow(record(1))
    shape = borrow(record(153))
    proof = borrow(record(78))
    tx = mutable(39)
    method(101, pbs + "convert", [record(140)], record(10))
    method(111, "alloc::vec::impl::deref", [borrow(record(135))], sources)
    method(112, pbs + "canonical::stages::impl::verify_hadamard_deferred",
           [tx, shape, sources, backend, proof], record(152))
    method(130, "core::option::impl::is_some", [borrow(record(169))], boolean)
    method(131, pbs + "canonical::build_role0_virtual_stage_claims",
           [size] * 4 + [boolean, claim, tup(record(55), record(148), record(24)),
                         tup(claim, claim, record(149)), tup(claim, claim, claim)], record(173))
    method(191, "alloc::vec::impl::new", [], record(170))
    method(358, rel + "verify_deferred_canonical", [tx, shape, sources, proof], record(308))
    method(739, op + "from_residual", [record(305)], record(308))
    method(740, rel + "canonical_shape", [shape, backend], record(153))
    method(743, rel + "convert", [record(204)], record(140))
    method(750, rel + "bind_sources", [tx, shape, sources, boolean], record(497))
    method(757, rel + "single_claim", [record(149), borrow({"Slice": record(26)})], claim)
    method(967, key + "convert", [record(140)], record(183))
    for i, src, dst in [(113, 152, 151), (132, 173, 172), (751, 497, 496), (753, 499, 498), (968, 601, 600)]:
        method(i, op + "branch", [record(src)], record(dst))
    for i, src, via, dst in [(359, 308, 101, 152), (752, 336, 743, 499), (755, 339, 743, 497), (966, 308, 967, 601)]:
        method(i, op + "map_err", [record(src), convert(via)], record(dst))


def folded_check(types, method, mutable):
    protocol = "snarks::packed_key_switch::canonical::protocol::"
    folded = protocol + "folded::"
    size = {"Literal": {"UInt": "Usize"}}
    tx = mutable(39)
    backend = borrow(record(1))
    proof = borrow(record(185))
    types[191] = vector(191, record(192))
    types[185] = declaration(185, protocol + "SharedKeyFoldedRelationProof", {"Struct": [
        {"name": "checks", "ty": record(191)}, {"name": "key_values", "ty": record(24)},
        {"name": "gate_coeff_ntt_values", "ty": record(23)}]})
    types[203] = declaration(203, "core::result::Result", {"Enum": [
        variant(0, "Ok", record(148)), variant(1, "Err", record(204))]})
    types[360] = declaration(360, "core::ops::control_flow::ControlFlow", {"Enum": [
        variant(0, "Continue", record(333)), variant(1, "Break", record(361))]})
    method(110, "snarks::packed_pbs::canonical::shape", [size, size, size], record(153))
    method(162, folded + "fold_weights", [tx, size, size, {"Literal": "Bool"}], record(25))
    method(179, folded + "verify_shared",
           [tx, backend, borrow(record(153)), proof, borrow({"Slice": record(26)}), size], record(203))
    method(321, "algebra::goldilocks::impl::one", [], record(5))
    method(483, "alloc::vec::impl::new", [], record(25))
    method(484, folded + "powers", [record(5), size], record(26))
    method(490, "alloc::vec::impl::index", [borrow(record(191)), size], borrow(record(192)))
    method(491, "core::result::impl::branch", [record(336)], record(360))
    method(492, "core::result::impl::from_residual", [record(361)], record(203))
    method(493, folded + "factors",
           [backend, size, proof, borrow({"Slice": record(5)}), size, size], record(25))
    method(965, "snarks::packed_key_switch::product_shape_dimensions", [size, size, size], record(153))


def gkr_tree(types, method, mutable):
    lookup = "snarks::packed_extension_lookup::canonical::"
    mult = lookup + "mult_gkr::"
    verify = mult + "verifier::"
    gkr = lookup + "gkr::"
    op = "core::result::impl::"
    vec = "alloc::vec::impl::"
    tx = mutable(560)
    transcript = "helper::transcript::"
    ext = "algebra::extension::binomial_extension::"
    size = {"Literal": {"UInt": "Usize"}}
    word = {"Literal": {"UInt": "U64"}}
    label = borrow({"Slice": {"Literal": {"UInt": "U8"}}})

    def length(n):
        return {"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", str(n)]}}}}

    def tup(*args):
        return {"Adt": {"id": "Tuple", "generics": {"types": list(args)}}}

    def enum(i, name, payloads):
        variants = [variant(j, n, v) for j, (n, v) in enumerate(payloads)]
        for v in variants:
            if v["fields"][0]["ty"] is None:
                v["fields"] = []
        types[i] = declaration(i, name, {"Enum": variants})

    types[7] = declaration(7, ext + "BinomialExtensionField", "Opaque")
    types[7]["item_meta"]["name"].append({"Instantiated": {
        "skip_binder": {"types": [record(5)], "const_generics": [length(6)]}}})
    types[560] = declaration(560, transcript + "Transcript", {})
    types[560]["item_meta"]["name"].append({"Instantiated": {"skip_binder": {"types": [record(7)]}}})
    elements = {"Array": [record(7), length(2)]}
    types[27] = vector(27, elements)
    for i, item in [(28, 7), (441, 72), (442, 443), (518, 28), (667, 668)]:
        types[i] = vector(i, record(item))
    for i, name, fields in [
        (245, mult + "Proof", [("multiplicities", 441), ("top_evals", 27), ("layers", 442),
                               ("source_values", 25), ("source_opening", None)]),
        (443, mult + "LayerProof", [("sumcheck", 667), ("child_evals", 27)]),
        (668, gkr + "CubicPoly", [(f"c{j}", 7) for j in range(4)]),
    ]:
        types[i] = declaration(i, name, {"Struct": [
            {"name": n, "ty": record(t) if t else tup()} for n, t in fields]})
    values = borrow({"Slice": record(7)})
    pairs = borrow({"Slice": elements})
    layers = borrow({"Slice": record(443)})
    cubics = borrow({"Slice": record(668)})
    outcome = tup(record(518), record(28), record(28))
    triple = tup(record(28), record(28), record(28))
    claim = tup(record(28), record(7))
    enum(770, verify + "LayerError", [(s, None) for s in ("Shape", "Recurrence", "Terminal")])
    enum(771, "core::option::Option", [("None", None), ("Some", tup(record(7), values, values))])
    for i, ok, err in [(769, outcome, 770), (773, outcome, 318), (964, record(37), 770),
                       (965, triple, 770), (1119, claim, 770)]:
        enum(i, "core::result::Result", [("Ok", ok), ("Err", record(err))])
    for i, good, bad in [(772, outcome, 520), (963, triple, 964), (1118, claim, 964)]:
        enum(i, "core::ops::control_flow::ControlFlow", [("Continue", good), ("Break", record(bad))])
    method(234, ext + "impl::mul", [record(7), record(7)], record(7))
    method(906, transcript + "impl::get_challenge", [tx, label], record(7))
    method(921, "core::cmp::PartialEq::ne", [borrow(record(7)), borrow(record(7))], {"Literal": "Bool"})
    for i, ty, item in [(509, 28, values), (910, 27, pairs), (1356, 442, layers), (2554, 667, cubics)]:
        method(i, vec + "deref", [borrow(record(ty))], item)
    for i, ty in [(897, 27), (2552, 667)]:
        method(i, vec + "len", [borrow(record(ty))], size)
    for i, item in [(1044, values), (1983, layers), (2928, cubics)]:
        method(i, "core::slice::impl::len", [item], size)
    for i, push, ty, elem in [(1045, 1046, 28, 7), (1984, 1988, 518, 28)]:
        method(i, vec + "with_capacity", [size], record(ty))
        method(push, vec + "push", [mutable(ty), record(elem)], tup())
    for i, payload in [(1980, pairs), (2560, tup(word, borrow(record(27)))),
                       (2930, tup(word, word, borrow(record(668))))]:
        method(i, transcript + "impl::append_message", [tx, label, borrow(payload)], tup())
    first = pair(record(28), record(28))
    method(1355, verify + "begin_tree", [tx, pairs], first)
    method(1357, verify + "verify_layers", [tx, layers, first, record(771)], record(769))
    method(1358, op + "map_err", [record(769), record(774)], record(773))
    for i, src, dst in [(1359, 773, 772), (1986, 965, 963), (2556, 1119, 1118)]:
        method(i, op + "branch", [record(src)], record(dst))
    for i, dst in [(1987, 769), (2557, 965)]:
        method(i, op + "from_residual", [record(964)], record(dst))
    method(1981, verify + "coordinate", [record(7), values], record(28))
    method(1982, verify + "interpolate", [pairs, record(7)], record(28))
    method(1985, verify + "transition", [tx, size, borrow(record(443)), values, values, record(771)], record(965))
    method(2553, verify + "combine_values", [values, record(7)], claim)
    method(2555, verify + "cubic_rounds", [tx, size, cubics, record(7)], record(1119))
    method(2558, verify + "equality", [values, values], record(7))
    method(2559, verify + "combine_products", [values, pairs], record(7))
    method(2929, gkr + "impl::boolean_sum", [borrow(record(668))], record(7))
    method(2931, gkr + "impl::eval", [borrow(record(668)), record(7)], record(7))

    lookup = "snarks::packed_extension_lookup::"
    cfg = "snarks::packed_tuple_lookup::"
    u32 = {"Literal": {"UInt": "U32"}}
    boolean = {"Literal": "Bool"}
    ticket = tup(size, record(764))
    requests = borrow({"Slice": record(310)})
    counts = borrow({"Slice": u32})
    mults = borrow({"Slice": record(72)})
    table = borrow({"Slice": record(26)})
    config = borrow(record(500))
    for i, elem in [(72, u32), (309, record(310)), (763, ticket)]:
        types[i] = vector(i, elem)
    for i, name, fields in [
        (310, lookup + "deferred::Request", [("config", record(500)), ("source_slots", record(55))]),
        (500, cfg + "Config", [("logical_len", size), ("table", record(25)), ("repetitions", size)]),
        (764, verify + "Coin", [("powers", record(28)), ("r", record(7))]),
    ]:
        types[i] = declaration(i, name, {"Struct": [{"name": n, "ty": t} for n, t in fields]})
    for i, ok, err in [(355, 37, tup()), (520, 37, record(318)), (751, 309, record(318)),
                       (766, 763, record(318)), (767, 763, tup())]:
        enum(i, "core::result::Result", [("Ok", record(ok)), ("Err", err)])
    for i, good, bad in [(750, 309, 520), (765, 763, 520), (962, 763, 355)]:
        enum(i, "core::ops::control_flow::ControlFlow", [("Continue", record(good)), ("Break", record(bad))])
    for i, ty, data in [(433, 72, counts), (1349, 441, mults)]:
        method(i, vec + "deref", [borrow(record(ty))], data)
    for i, proof in [(1328, 1), (1711, 628)]:
        method(i, mult + "canonical_requests", [requests, borrow(record(proof))], record(751))
    for i, src, dst in [(1330, 751, 750), (1354, 766, 765), (1977, 767, 962)]:
        method(i, op + "branch", [record(src)], record(dst))
    method(1331, vec + "as_slice", [borrow(record(309))], requests)
    for i, data in [(1335, requests), (1536, pairs)]:
        method(i, "core::slice::impl::len", [data], size)
    for i, ty in [(1343, 442), (2544, 763)]:
        method(i, vec + "len", [borrow(record(ty))], size)
    method(1345, cfg + "impl::num_columns", [config], size)
    method(1350, verify + "correct_totals", [requests, mults, word], boolean)
    method(1351, mult + "child_mult", [mutable(39), mults], record(560))
    method(1352, verify + "top_products", [tx, requests, mults, pairs], record(767))
    for i, err in [(1353, 768), (1715, 919)]:
        method(i, op + "map_err", [record(767), record(err)], record(766))
    method(1965, cfg + "impl::table", [config], table)
    method(1974, vec + "with_capacity", [size], record(763))
    method(1975, transcript + "impl::append_message", [tx, label, borrow(size)], tup())
    method(1976, verify + "repeated_products", [tx, size, config, counts, pairs, record(763)], record(767))
    method(1978, op + "from_residual", [record(355)], record(767))
    method(2514, cfg + "impl::repetitions", [config], size)
    method(2543, lookup + "tuple_draw", [tx, size, table], tup(record(28), record(28), record(7)))
    method(2545, verify + "product", [values, record(7), counts], record(7))
    method(2546, vec + "push", [mutable(763), ticket], tup())
    method(2923, lookup + "tuple_powers", [size, record(7)], record(28))
    method(2924, lookup + "tuple_values", [table, values], record(28))
    method(2925, lookup + "tuple_rejected", [values, record(7)], boolean)

    # Registry and geometry checks use the parent transcript.
    def callback(i):
        return {"FnDef": {"skip_binder": {"kind": {"Fun": {"Regular": i}}}}}

    tx = mutable(39)
    option = "core::option::Option"
    opt = "core::option::impl::"
    num = "core::num::impl::"
    sl = "core::slice::impl::"
    pair_sizes = tup(size, size)
    triple = tup(size, size, size)
    terms = borrow({"Slice": record(312)})
    for i, elem in [(311, record(312)), (501, tup(record(5), size)),
                    (510, tup(record(3), borrow(record(70)))), (631, record(632)), (762, boolean)]:
        types[i] = vector(i, elem)
    for i, name, fields in [
        (79, "snarks::packed_decomposition::canonical::gkr::VirtualMultProof",
         [("borrow_commitments", record(77)), ("comparisons", record(245))]),
        (122, "snarks::packed_decomposition::Config",
         [("basis_bits", u32), ("logical_len", size), ("repetitions", size)]),
        (313, gkr + "VirtualLinear", [("constant", record(5)), ("terms", record(501))]),
        (627, mult + "verify_stacked_virtual::closure", []),
        (628, mult + "StackedVirtualPcs", [("base", borrow(record(1))), ("num_vars", size), ("width", size)]),
        (632, "snarks::packed_oracle::CanonicalVerifierOracle",
         [("parameters", borrow(record(628))), ("commitment", borrow(record(70)))]),
    ]:
        types[i] = declaration(i, name, {"Struct": [{"name": n, "ty": t} for n, t in fields]})
    jobs = tup(record(309), record(311))
    enum(314, "core::ops::control_flow::ControlFlow", [("Continue", jobs), ("Break", record(289))])
    enum(315, "core::result::Result", [("Ok", jobs), ("Err", record(128))])
    decomposition = "snarks::packed_decomposition::canonical::gkr::"
    base = borrow(record(1))
    digits = borrow({"Slice": record(136)})
    roots = borrow({"Slice": record(70)})
    prefix = [tx, borrow(record(122)), base, base]
    enum(156, "core::result::Result", [("Ok", tup(record(55), record(148), record(24))), ("Err", record(128))])
    method(114, decomposition + "registry::digit_oracles", [base, roots, size, boolean], tup(record(135), record(135)))
    method(115, decomposition + "verify_pair_virtual_deferred",
           prefix + [{"Array": [digits, length(2)]}, borrow(record(79))], record(156))
    method(369, decomposition + "registry::ordered_sources", [digits, digits, base, roots], record(135))
    method(969, decomposition + "verify_single_virtual_deferred", prefix + [digits, borrow(record(79))], record(156))
    method(370, decomposition + "registry::virtual_requests",
           [borrow(record(122)), boolean, boolean], record(315))
    method(371, op + "branch", [record(315)], record(314))
    method(372, vec + "deref", [borrow(record(309))], requests)
    method(373, vec + "deref", [borrow(record(311))], terms)
    method(374, mult + "verify_deferred_with_virtual",
           [tx, borrow(record(1)), borrow({"Slice": record(136)}), requests, terms, borrow(record(245))], record(317))
    method(506, mult + "verify_stacked_virtual",
           [tx, borrow(record(1)), size, size, requests, terms, borrow(record(245))], record(367))
    for i, ptr in [(312, record(313)), (504, u32), (522, tup(record(3), values, values)),
                   (701, borrow(record(136))), (916, borrow(record(632))), (1115, pair_sizes)]:
        enum(i, option, [("None", None), ("Some", ptr)])
    for i, output, error in [(507, u32, 478), (513, record(510), 121),
                             (521, tup(record(518), record(28), tup(record(55), record(148), record(24))), 318)]:
        enum(i, "core::result::Result", [("Ok", output), ("Err", record(error))])
    for i, output, fn in [(625, u32, 1035), (629, record(3), 1038), (752, borrow(record(136)), 1327),
                          (760, triple, 1336), (914, borrow(record(632)), 1710), (1116, pair_sizes, 2527),
                          (1191, size, 2904), (1196, record(510), 2911)]:
        enum(i, "core::ops::control_flow::ControlFlow", [("Continue", output), ("Break", record(520))])
        enum(i + 1, "core::result::Result", [("Ok", output), ("Err", record(318))])
        method(fn, op + "branch", [record(i + 1)], record(i))
    for fn, name, args_, ty in [
        (319, "checked_shl", [size, u32], record(169)), (378, "is_power_of_two", [size], boolean),
        (442, "next_power_of_two", [size], size), (500, "saturating_sub", [size, size], size),
        (501, "ilog2", [size], u32), (759, "checked_ilog2", [size], record(504)),
    ]:
        method(fn, num + name, args_, ty)
    method(764, "core::convert::num::ptr_try_from_impls::impl::try_from", [size], record(507))
    slots = borrow({"Slice": size})
    method(865, vec + "deref", [borrow(record(55))], slots)
    stacked = borrow(record(628))
    method(1034, opt + "ok_or_else", [record(504), record(627)], record(626))
    method(1037, mult + "impl::context", [stacked], record(630))
    method(1039, mult + "stacked_virtual_slot_commitments", [borrow(record(3)), size], record(77))
    method(1040, mult + "stacked_oracles", [stacked, borrow({"Slice": record(70)})], record(631))
    method(1041, vec + "deref", [borrow(record(631))], borrow({"Slice": record(632)}))
    method(1338, sl + "iter", [requests], record(702))
    method(1341, mult + "used_slots", [size, requests, terms], record(762))
    method(1721, mult + "impl::num_vars", [stacked], size)
    method(1946, sl + "is_empty", [requests], boolean)
    method(1949, transcript + "impl::append_message", [tx, label, borrow(requests)], tup())
    method(2513, cfg + "impl::logical_len", [config], size)
    method(2524, opt + "unwrap", [record(1115)], pair_sizes)
    for i, ty in [(2528, 761), (2905, 1117)]:
        method(i, op + "from_residual", [record(520)], record(ty))
    for i, closure in [(2903, 1193), (2908, 1194), (3137, 1241), (3138, 1242)]:
        method(i, opt + "ok_or_else", [record(169), record(closure)], record(1192))
    for i, ty, mapper, out in [(1701, 279, 1368, 630), (2376, 630, 1724, 630), (2906, 507, 2907, 626),
                               (2910, 513, 1368, 1197), (3141, 1197, 1724, 1197)]:
        method(i, op + "map_err", [record(ty), callback(mapper)], record(out))
    method(2912, transcript + "impl::append_message",
           [tx, label, borrow(tup(config, size, record(3), record(510)))], tup())
    method(3135, mult + "impl::width", [stacked], size)
    for i, receiver, closure in [(1947, 702, 952), (1948, 494, 953), (2369, 702, 1086),
                                 (2371, 923, 1087), (2909, 494, 1195), (3139, 923, 1243)]:
        method(i, "core::slice::iter::impl::any", [mutable(receiver), record(closure)], boolean)
    for base, oracle, src, first, params, tag, it, check, issue, ordinal in [
        (1, 136, 135, 1325, 701, 754, 494, 1334, 1950, 2525),
        (628, 632, 631, 1708, 916, 917, 923, 1712, 2372, 2845),
    ]:
        helper = borrow(record(base))
        registry = borrow({"Slice": record(oracle)})
        method(first, sl + "first", [registry], record(params))
        method(first + 1, opt + "ok_or_else", [record(params), record(tag)], record(753 if base == 1 else 915))
        method(399 if base == 1 else 1713, sl + "len", [registry], size)
        method(736 if base == 1 else 2368, sl + "is_empty", [registry], boolean)
        method(746 if base == 1 else 2370, sl + "iter", [registry], record(it))
        method(770 if base == 1 else 3140, "snarks::packed_oracle::oracle_contexts",
               [registry], record(513 if base == 1 else 1197))
        args_ = [tx, helper, registry, requests]
        method(792 if base == 1 else 1042, mult + "verify_inner_algebra",
               args_ + [terms, borrow(record(245)), record(522)], record(521))
        method(check, mult + "preflight", args_, record(761))
        method(issue, mult + "issue_requests", args_.copy(), record(761))
        method(ordinal, mult + "ordinal_sources", [registry, slots], record(src))
        method(ordinal + 1, lookup + "canonical::bind", [tx, config, helper, registry], record(1117))
    claims = tup(record(55), record(148), record(24))
    types[368] = declaration(368, "algebra::matrix_weighted::BroadcastQuery", {"Struct": [
        {"name": "query", "ty": record(149)}, {"name": "post_matrix", "ty": record(376)}]})
    for i in (774, 920):
        types[i] = declaration(i, mult + "verify_inner_algebra::closure#3", {"Struct": []})
    enum(376, option, [("None", None), ("Some", record(268))])
    for i, output, err in [(317, claims, 318), (367, record(28), 318), (371, record(368), 372),
                           (782, record(368), 318), (784, record(28), 372), (786, record(55), 318)]:
        enum(i, "core::result::Result", [("Ok", output), ("Err", record(err))])
    for i, ty, fn, output in [(781, 782, 1369, record(368)), (783, 367, 1374, record(28)),
                              (785, 786, 1382, record(55)), (787, 317, 1384, claims)]:
        enum(i, "core::ops::control_flow::ControlFlow", [("Continue", output), ("Break", record(520))])
        method(fn, op + "branch", [record(ty)], record(i))
    method(513, "snarks::packed_extension::scalar_query", [size, size, values], record(371))
    method(625, vec + "index", [borrow(record(55)), size], borrow(size))
    method(1329, op + "from_residual", [record(520)], record(521))
    method(1365, op + "map_err", [record(371), callback(1366)], record(782))
    method(1366, lookup + "convert", [record(372)], record(318))
    method(1371, vec + "index", [borrow(record(762)), size], borrow(boolean))
    method(1372, verify + "project_terminal", [borrow(record(368)), size, table], record(784))
    method(1373, op + "map_err", [record(784), callback(1366)], record(367))
    tickets = borrow({"Slice": ticket})
    method(1376, vec + "deref", [borrow(record(763))], tickets)
    method(1377, verify + "terminal", [requests, terms, tickets, values, values], boolean)
    method(1378, transcript + "impl::append_message", [mutable(560), label, borrow(record(25))], tup())
    method(1379, lookup + "finish_child", [mutable(39), mutable(560)], tup())
    mask = borrow({"Slice": boolean})
    method(1380, vec + "deref", [borrow(record(762))], mask)
    method(1716, op + "map_err", [record(769), record(920)], record(773))
    for oracle, params, unique, select in [(136, 1, 1381, 1383), (632, 628, 1726, 1727)]:
        method(unique, mult + "unique_used_sources",
               [borrow({"Slice": record(oracle)}), mask, table], record(786))
        method(select, mult + "selected_claims",
               [borrow(record(params)), record(55), borrow({"Slice": record(150)}), table], record(317))
    types[186] = declaration(186, decomposition + "FusedBatchVirtualMultProof", {"Struct": [
        {"name": "borrow_commitments_per_gate", "ty": record(184)},
        {"name": "comparisons", "ty": record(245)}, {"name": "per_gate_evals", "ty": record(24)}]})
    for i, ty in [(207, record(149)), (289, record(37)), (366, record(28)), (370, record(368)),
                  (374, boolean), (375, boolean)]:
        enum(i, "core::result::Result", [("Ok", ty), ("Err", record(372 if i == 375 else 128))])
    for i, output in [(365, record(28)), (369, record(368)), (373, boolean)]:
        enum(i, "core::ops::control_flow::ControlFlow", [("Continue", output), ("Break", record(289))])
        method({365: 508, 369: 516, 373: 519}[i], op + "branch", [record(i + 1)], record(i))
    convert = "snarks::packed_decomposition::convert"
    method(376, convert, [record(318)], record(128))
    method(499, op + "from_residual", [record(289)], record(207))
    method(507, op + "map_err", [record(367), callback(376)], record(366))
    method(512, decomposition + "projection::split_point", [values, size, size], tup(record(28), record(28)))
    method(514, op + "map_err", [record(371), callback(515)], record(370))
    method(515, convert, [record(372)], record(128))
    method(517, decomposition + "projection::matches",
           [borrow(record(368)), size, size, values, borrow({"Slice": record(25)}), table], record(375))
    method(518, op + "map_err", [record(375), callback(515)], record(374))
    method(520, transcript + "impl::append_message", [tx, label, borrow(record(24))], tup())


class ProjectedEntryTest(unittest.TestCase):
    def setUp(self):
        unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        variants = [variant(0, "Ok", unit), variant(1, "Err", record(10))]
        self.types = {9: declaration(9, "core::result::Result", {"Enum": variants}),
                      17: declaration(17, "alloc::sync::Arc", "Opaque")}
        self.types[17]["item_meta"]["name"].append({"Instantiated": {
            "skip_binder": {"types": ["pcs::projected::joint::Code", "alloc::alloc::Global"]}}})
        for i, (name, fields) in joint_abi.RECORDS.items():
            self.types[i] = declaration(i, name, {"Struct": [{"name": n} for n in fields]})
        setup_types(self.types, joint_abi.SETUP, joint_abi.ENUMS, gold=5, owned=32)
        for i, f in enumerate(self.types[4]["kind"]["Struct"]):
            f["ty"] = record(5) if i % 2 else borrow({"Slice": record(5)})
        usize = {"Literal": {"UInt": "Usize"}}
        self.types[26] = vector(26, record(5))
        self.types[52] = vector(52, pair(record(26), record(5)))
        self.types[53] = vector(53, pair(record(54), record(54)))
        self.types[55] = vector(55, usize)
        wires = [variant(0, "ProgramInput", usize), variant(1, "GateOutput", usize)]
        self.types[54] = declaration(54, entry_abi.PUBLIC + "WireRef", {"Enum": wires})
        for f, i in zip(self.types[14]["kind"]["Struct"], (52, 53, 55, 52), strict=True):
            f["ty"] = record(i)
        self.functions = {}

        def method(i, name, args, result):
            self.functions[i] = dict(declaration(i, name, {}), signature={
                "is_unsafe": False, "inputs": args, "output": result})

        def mutable(i):
            return {"Ref": ["Erased", record(i), "Mut"]}

        def refs(names):
            return [{"name": name, "ty": borrow(record(1))} for name in names.split()]

        four = {"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", "4"]}}}}
        fields = refs("coefficients evaluations key inputs borrows helper")
        fields.append({"name": "accumulators", "ty": {"Array": [borrow(record(1)), four]}})
        fields.extend(refs("monomial"))
        fields.append({"name": "final_stage", "ty": record(91)})
        self.types[43] = declaration(43, "snarks::packed_pbs::canonical::Parameters",
                                     {"Struct": fields})
        self.types[91] = declaration(91, "snarks::packed_key_switch::canonical::protocol::Parameters",
                                     {"Struct": refs("coefficients evaluations key input borrows helper")})
        method(22, entry_abi.PUBLIC + "parameters", [borrow(record(0))], record(43))
        self.types[77] = vector(77, record(70))
        self.types[135] = vector(135, record(136))
        self.types[174] = vector(174, borrow(record(70)))
        self.types[136] = declaration(136, "snarks::packed_oracle::CanonicalVerifierOracle", {
            "Struct": [{"name": "parameters", "ty": borrow(record(1))},
                       {"name": "commitment", "ty": borrow(record(70))}]})
        for i, ty in [(175, record(70)), (218, {"Slice": record(70)})]:
            self.types[i] = declaration(i, "core::option::Option", {"Enum": [
                dict(variant(0, "None", None), fields=[]), variant(1, "Some", borrow(ty))]})
        self.types[217] = declaration(217, "core::result::Result", {
            "Enum": [variant(0, "Ok", record(174)), variant(1, "Err", unit)]})
        roots = borrow({"Slice": record(70)})
        grid = borrow({"Slice": record(77)})
        columns = borrow({"Slice": record(136)})
        method(77, entry_abi.WHIR + "batchfold::projected::impl::width", [borrow(record(1))], usize)
        method(78, "snarks::packed_pbs::impl::decomposition", [borrow(record(47))], record(124))
        method(80, "snarks::packed_decomposition::impl::num_digits", [borrow(record(122))], record(127))
        method(97, "alloc::vec::impl::deref", [borrow(record(77))], roots)
        method(291, "core::slice::impl::len", [roots], usize)
        method(947, "snarks::packed_key_switch::impl::digits", [borrow(record(243))], record(587))
        fields = borrow({"Slice": record(5)})
        method(946, "snarks::packed_key_switch::canonical::protocol::bind_virtual_input_ntt",
               [mutable(39), borrow(record(91)), borrow(record(68)), fields, fields, record(5), roots],
               record(182))
        method(353, "snarks::packed_oracle::key_columns", [borrow(record(1)), roots], record(135))
        method(135, "snarks::virtual_schedule::direct_roots",
               [roots, record(175), columns, roots], record(174))
        method(195, "snarks::virtual_schedule::batch_roots",
               [usize, usize, grid, record(218), grid, columns], record(217))

        self.types[39] = declaration(39, "helper::transcript::Transcript", {})
        self.types[268] = declaration(268, "algebra::matrix_weighted::Matrix", "Opaque")
        self.types[268]["item_meta"]["name"].append({"Instantiated": {
            "skip_binder": {"types": [record(5)]}}})
        layouts = borrow({"Slice": record(176)})
        self.types[353] = declaration(353, "core::option::Option", {"Enum": [
            dict(variant(0, "None", None), fields=[]), variant(1, "Some", layouts)]})
        slices = [borrow({"Slice": borrow(record(70))}), borrow({"Slice": record(171)}), layouts]
        triple = {"Adt": {"id": "Tuple", "generics": {"types": list(slices)}}}
        self.types[180] = declaration(180, "core::result::Result", {"Enum": [
            variant(0, "Ok", triple), variant(1, "Err", unit)]})
        scalars = [usize] * 5 + [{"Literal": "Bool"}] * 3 + [usize]
        method(142, "snarks::virtual_schedule::checked", scalars + slices, record(180))
        method(129, entry_abi.WHIR + "batchfold::projected::impl::lift_logical_rows",
               [borrow(record(1))], record(169))
        base = entry_abi.WHIR + "batchfold::projected::impl::verify_deferred"
        for i, suffix, extra in [(140, "_multi_root", []),
                                 (148, "_multi_root_with_layouts", [layouts]),
                                 (454, "", [record(353)])]:
            method(i, base + suffix, [borrow(record(1)), mutable(39),
                                     borrow({"Slice": borrow(record(70))}),
                                     borrow({"Slice": record(171)}), *extra, borrow(record(8))],
                   record(120))

        for scan, callback, tag, it, row, capture, _ in joint_abi.PREDICATES:
            cap = borrow(usize if capture == "Usize" else record(capture))
            self.types[tag] = declaration(tag, "closure", {"Struct": [{"ty": cap}]})
            method(scan, "core::slice::iter::impl::any", [mutable(it), record(tag)],
                   {"Literal": "Bool"})
            arg = {"Adt": {"id": "Tuple", "generics": {"types": [borrow(record(row))]}}}
            method(callback, joint_abi.PREFLIGHT[callback][1], [mutable(tag), arg],
                   {"Literal": "Bool"})
        self.types[120] = declaration(120, "core::result::Result", {
            "Enum": [variant(0, "Ok", unit), variant(1, "Err", record(121))]})
        self.types[199] = declaration(199, "core::option::Option", {"Enum": [
            dict(variant(0, "None", None), fields=[]), variant(1, "Some", borrow(record(26)))]})
        method(74, joint_abi.PREFLIGHT[74][1],
               [borrow(record(1)), borrow({"Slice": record(5)})], record(120))
        method(158, "core::iter::range::impl::next", [mutable(144)], record(169))
        method(177, "core::slice::iter::impl::next", [mutable(198)], record(199))
        for n, row, it, dest in [(86, 77, 568, 387), (87, 26, 401, 198)]:
            method(n, "alloc::vec::impl::len", [borrow(record(row))], usize)
            method(it, "core::slice::impl::iter", [borrow({"Slice": record(row)})], record(dest))

        switch_tables(self.types, method)
        point_loop(self.types, method, mutable)
        switch_claims(self.types, method)
        extraction(self.types, method, mutable)
        zero_check(self.types, method, mutable)
        folded_check(self.types, method, mutable)
        direct_check(self.types, method, mutable)
        gkr_tree(self.types, method, mutable)
        for j, (stmt, proof) in enumerate(joint_abi.SURFACES):
            arg = {"Slice": record(4)} if isinstance(stmt, tuple) else record(stmt)
            for i in (j, j + 4):
                inputs = [borrow(record(0)), borrow(record(2)), borrow(arg), borrow(record(proof))]
                self.functions[i] = dict(declaration(i, "entry", {}), signature={
                    "is_unsafe": False, "inputs": inputs, "output": record(9)})
        self.c = SimpleNamespace(resolve=lambda ty: ty, types=self.types, ty_name=lambda x: x,
                                 functions=self.functions)

    def test_supported(self):
        joint_abi.check(self.c)

    def test_packed_table_order(self):
        table = "pub struct PackedTable<F> { num_vars: usize, width: usize, values: Vec<F>, }"
        joint_abi.check_packed_table(table)
        with self.assertRaisesRegex(ValueError, "packed table fields"):
            joint_abi.check_packed_table(table.replace("num_vars: usize, width", "width: usize, num_vars"))

    def test_table_instance(self):
        self.types[581]["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"] = [record(3)]
        with self.assertRaisesRegex(ValueError, "packed table instance"):
            joint_abi.check(self.c)

    def test_switch_branch_tag(self):
        self.types[640]["kind"]["Enum"][1]["discriminant"]["Scalar"]["Signed"][1] = "0"
        with self.assertRaisesRegex(ValueError, "setup tag"):
            joint_abi.check(self.c)

    def test_table_payload(self):
        tup = self.types[584]["kind"]["Enum"][0]["fields"][0]["ty"]
        tup["Adt"]["generics"]["types"][3] = record(639)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_switch_arguments(self):
        for i in (941, 957, 1075, 1085):
            with self.subTest(function=i):
                sig = self.functions[i]["signature"]
                arg = sig["inputs"][2]
                sig["inputs"][2] = borrow(record(5))
                with self.assertRaisesRegex(ValueError, "switch table signature"):
                    joint_abi.check(self.c)
                sig["inputs"][2] = arg

    def test_switch_vector_receiver(self):
        for i in (152, 153, 156, 160, 164, 165, 175, 178, 503, 1073, 1074, 1088):
            with self.subTest(function=i):
                sig = self.functions[i]["signature"]
                receiver = sig["inputs"][0]
                sig["inputs"][0] = borrow(record(5))
                with self.assertRaisesRegex(ValueError, "switch table signature"):
                    joint_abi.check(self.c)
                sig["inputs"][0] = receiver

    def test_switch_digit_row_type(self):
        self.functions[503]["signature"]["output"] = borrow(record(26))
        with self.assertRaisesRegex(ValueError, "switch table signature"):
            joint_abi.check(self.c)

    def test_switch_range_identity(self):
        self.functions[157]["signature"]["output"] = record(169)
        with self.assertRaisesRegex(ValueError, "switch table signature"):
            joint_abi.check(self.c)

    def test_gkr_projection_signatures(self):
        for i in (376, 499, 507, 508, 512, 514, 515, 516, 517, 518, 519, 520):
            with self.subTest(function=i):
                self.functions[i]["signature"]["is_unsafe"] = True
                with self.assertRaisesRegex(ValueError, "GKR projection signature"):
                    joint_abi.check_gkr_projection(self.c)
                self.functions[i]["signature"]["is_unsafe"] = False

    def test_gkr_projection_grid_order(self):
        args = self.functions[517]["signature"]["inputs"]
        args[-2], args[-1] = args[-1], args[-2]
        with self.assertRaisesRegex(ValueError, "GKR projection signature"):
            joint_abi.check_gkr_projection(self.c)

    def test_gkr_projection_fields(self):
        self.types[186]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check_gkr_projection(self.c)

    def test_gkr_projection_results(self):
        for i in (207, 289, 365, 366, 369, 370, 373, 374, 375):
            with self.subTest(layout=i):
                field = self.types[i]["kind"]["Enum"][0]["fields"][0]
                old, field["ty"] = field["ty"], record(25)
                with self.assertRaisesRegex(ValueError, "setup payload"):
                    joint_abi.check_gkr_projection(self.c)
                field["ty"] = old

    def test_gkr_leaf_signatures(self):
        for i in (513, 625, 1329, 1365, 1366, 1369, 1371, 1372, 1373, 1374, 1376, 1377,
                  1378, 1379, 1380, 1381, 1382, 1383, 1384, 1716, 1726, 1727):
            with self.subTest(function=i):
                self.functions[i]["signature"]["is_unsafe"] = True
                with self.assertRaisesRegex(ValueError, "GKR leaf signature"):
                    joint_abi.check_gkr_leaf(self.c)
                self.functions[i]["signature"]["is_unsafe"] = False

    def test_gkr_leaf_post_matrix(self):
        self.types[376]["kind"]["Enum"][1]["fields"][0]["ty"] = record(150)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check_gkr_leaf(self.c)

    def test_gkr_leaf_query_order(self):
        self.types[368]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check_gkr_leaf(self.c)

    def test_gkr_leaf_forms_before_coins(self):
        args = self.functions[1377]["signature"]["inputs"]
        args[1], args[2] = args[2], args[1]
        with self.assertRaisesRegex(ValueError, "GKR leaf signature"):
            joint_abi.check_gkr_leaf(self.c)

    def test_gkr_leaf_registry_type(self):
        self.functions[1726]["signature"]["inputs"][0] = borrow({"Slice": record(136)})
        with self.assertRaisesRegex(ValueError, "GKR leaf signature"):
            joint_abi.check_gkr_leaf(self.c)

    def test_gkr_leaf_selected_claim_order(self):
        for i in (317, 787):
            with self.subTest(record=i):
                types = self.types[i]["kind"]["Enum"][0]["fields"][0]["ty"]["Adt"]["generics"]["types"]
                types[1], types[2] = types[2], types[1]
                with self.assertRaisesRegex(ValueError, "setup payload"):
                    joint_abi.check_gkr_leaf(self.c)
                types[1], types[2] = types[2], types[1]

    def test_gkr_preflight_signatures(self):
        for i in (114, 115, 319, 369, 370, 371, 372, 373, 374, 378, 399, 442, 500, 501, 506, 736,
                  746, 759, 764, 770, 792, 865, 969, 1034, 1035, 1037, 1038, 1039, 1040,
                  1041, 1042, 1325, 1326, 1327, 1334, 1336, 1338, 1341, 1701, 1708, 1709, 1710, 1712,
                  1713, 1721, 1946, 1947, 1948, 1949, 1950, 2368, 2369, 2370, 2371, 2372, 2376, 2513,
                  2524, 2525, 2526, 2527, 2528, 2845, 2846, 2903, 2904, 2905, 2906, 2908, 2909, 2910,
                  2911, 2912, 3135, 3137, 3138, 3139, 3140, 3141):
            with self.subTest(function=i):
                self.functions[i]["signature"]["is_unsafe"] = True
                with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
                    joint_abi.check_gkr_preflight(self.c)
                self.functions[i]["signature"]["is_unsafe"] = False

    def test_gkr_preflight_layouts(self):
        for i in (79, 122, 313, 628, 632):
            with self.subTest(record=i):
                fields = self.types[i]["kind"]["Struct"]
                fields.reverse()
                with self.assertRaisesRegex(ValueError, "setup fields"):
                    joint_abi.check_gkr_preflight(self.c)
                fields.reverse()

    def test_gkr_registry_pair_size(self):
        pair = self.functions[115]["signature"]["inputs"][4]
        pair["Array"][1]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "1"
        with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_registry_digit_count_type(self):
        self.functions[114]["signature"]["inputs"][2] = {"Literal": {"UInt": "U32"}}
        with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_registry_source_order(self):
        args = self.functions[369]["signature"]["inputs"]
        args[1], args[3] = args[3], args[1]
        with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_stack_log_width(self):
        self.types[504]["kind"]["Enum"][1]["fields"][0]["ty"] = {"Literal": {"UInt": "Usize"}}
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_stack_log_closure(self):
        self.types[627]["kind"]["Struct"].append({"name": "state", "ty": record(1)})
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_job_return_order(self):
        for i in (314, 315):
            with self.subTest(record=i):
                field = self.types[i]["kind"]["Enum"][0]["fields"][0]
                field["ty"] = pair(record(311), record(309))
                with self.assertRaisesRegex(ValueError, "setup payload"):
                    joint_abi.check_gkr_preflight(self.c)
                field["ty"] = pair(record(309), record(311))

    def test_gkr_job_views(self):
        for i, j in [(374, 3), (506, 4)]:
            with self.subTest(function=i):
                args = self.functions[i]["signature"]["inputs"]
                args[j], args[j+1] = args[j+1], args[j]
                with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
                    joint_abi.check_gkr_preflight(self.c)
                args[j], args[j+1] = args[j+1], args[j]

    def test_gkr_preflight_triple(self):
        self.types[761]["kind"]["Enum"][0]["fields"][0]["ty"] = record(1115)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_preflight_slots(self):
        self.types[501] = vector(501, pair(record(5), record(7)))
        with self.assertRaisesRegex(ValueError, "GKR preflight vector"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_preflight_helper(self):
        self.functions[2846]["signature"]["inputs"][2] = borrow(record(1))
        with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_preflight_arg_order(self):
        args = self.functions[1950]["signature"]["inputs"]
        args[2], args[3] = args[3], args[2]
        with self.assertRaisesRegex(ValueError, "GKR preflight signature"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_preflight_mask(self):
        self.types[522]["kind"]["Enum"][1]["fields"][0]["ty"] = record(771)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check_gkr_preflight(self.c)

    def test_gkr_product_signatures(self):
        for i in (433, 1328, 1330, 1331, 1335, 1343, 1345, 1349, 1350, 1351, 1352, 1353, 1354, 1536,
                  1711, 1715, 1965, 1974, 1975, 1976, 1977, 1978, 2514, 2543, 2544, 2545, 2546, 2923,
                  2924, 2925):
            with self.subTest(function=i):
                self.functions[i]["signature"]["is_unsafe"] = True
                with self.assertRaisesRegex(ValueError, "GKR product signature"):
                    joint_abi.check_gkr_products(self.c)
                self.functions[i]["signature"]["is_unsafe"] = False

    def test_gkr_product_fields(self):
        for i in (310, 500, 764):
            with self.subTest(record=i):
                fields = self.types[i]["kind"]["Struct"]
                fields.reverse()
                with self.assertRaisesRegex(ValueError, "setup fields"):
                    joint_abi.check_gkr_products(self.c)
                fields.reverse()

    def test_gkr_ticket_index(self):
        self.types[763] = vector(763, pair(record(7), record(764)))
        with self.assertRaisesRegex(ValueError, "GKR product vector"):
            joint_abi.check(self.c)

    def test_gkr_product_multiplicities(self):
        self.types[72] = vector(72, {"Literal": {"UInt": "U64"}})
        with self.assertRaisesRegex(ValueError, "GKR product vector"):
            joint_abi.check(self.c)

    def test_gkr_ticket_push(self):
        self.functions[2546]["signature"]["inputs"][0] = borrow(record(763))
        with self.assertRaisesRegex(ValueError, "GKR product signature"):
            joint_abi.check(self.c)

    def test_gkr_tuple_hash(self):
        self.functions[2924]["signature"]["inputs"].reverse()
        with self.assertRaisesRegex(ValueError, "GKR product signature"):
            joint_abi.check(self.c)

    def test_gkr_product_residual(self):
        self.types[962]["kind"]["Enum"][1]["fields"][0]["ty"] = record(520)
        with self.assertRaises(ValueError):
            joint_abi.check_gkr_products(self.c)

    def test_gkr_tree_signatures(self):
        for i in (234, 509, 897, 906, 910, 921, 1044, 1045, 1046, 1355, 1356, 1357, 1358, 1359,
                  1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 2552, 2553, 2554, 2555,
                  2556, 2557, 2558, 2559, 2560, 2928, 2929, 2930, 2931):
            with self.subTest(function=i):
                self.functions[i]["signature"]["is_unsafe"] = True
                with self.assertRaisesRegex(ValueError, "GKR tree signature"):
                    joint_abi.check_gkr_tree(self.c)
                self.functions[i]["signature"]["is_unsafe"] = False

    def test_gkr_extension_degree(self):
        args = self.types[7]["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]
        args["const_generics"][0]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "5"
        with self.assertRaisesRegex(ValueError, "GKR extension field"):
            joint_abi.check(self.c)

    def test_gkr_child_transcript(self):
        self.types[560]["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"] = [record(5)]
        with self.assertRaisesRegex(ValueError, "GKR child transcript"):
            joint_abi.check(self.c)

    def test_gkr_evaluation_arity(self):
        self.types[27] = vector(27, record(7))
        with self.assertRaisesRegex(ValueError, "GKR vector"):
            joint_abi.check(self.c)

    def test_gkr_tree_fields(self):
        for i in (245, 443, 668):
            with self.subTest(record=i):
                fields = self.types[i]["kind"]["Struct"]
                fields.reverse()
                with self.assertRaisesRegex(ValueError, "setup fields"):
                    joint_abi.check_gkr_tree(self.c)
                fields.reverse()

    def test_gkr_cubic_result(self):
        self.types[1119]["kind"]["Enum"][0]["fields"][0]["ty"] = pair(record(7), record(28))
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_gkr_nested_pair_reference(self):
        self.functions[1980]["signature"]["inputs"][2] = self.functions[1355]["signature"]["inputs"][1]
        with self.assertRaisesRegex(ValueError, "GKR tree signature"):
            joint_abi.check(self.c)

    def test_direct_signatures(self):
        for i in (101, 111, 112, 113, 130, 131, 132, 191, 358, 359, 739, 740, 743, 750, 751, 752, 753,
                  755, 757, 966, 967, 968):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "direct signature"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_direct_proof_fields(self):
        for i, field in [(30, 4), (82, 2), (78, 0), (78, 1), (78, 2)]:
            with self.subTest(proof=i, field=field):
                cell = self.types[i]["kind"]["Struct"][field]
                ty = cell["ty"]
                cell["ty"] = record(185)
                with self.assertRaisesRegex(ValueError, "setup fields"):
                    joint_abi.check(self.c)
                cell["ty"] = ty

    def test_direct_claim_shape(self):
        self.functions[757]["signature"]["output"] = pair(record(149), record(25))
        with self.assertRaisesRegex(ValueError, "direct signature"):
            joint_abi.check(self.c)

    def test_direct_conversion(self):
        fn = self.functions[755]["signature"]["inputs"][1]["FnDef"]
        fn["skip_binder"]["kind"]["Fun"]["Regular"] = 967
        with self.assertRaisesRegex(ValueError, "direct signature"):
            joint_abi.check(self.c)

    def test_direct_residual(self):
        self.types[498]["kind"]["Enum"][1]["fields"][0]["ty"] = record(583)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_direct_rotation_claim_order(self):
        args = self.functions[131]["signature"]["inputs"]
        args[7], args[8] = args[8], args[7]
        with self.assertRaisesRegex(ValueError, "direct signature"):
            joint_abi.check(self.c)

    def test_folded_signatures(self):
        for i in (110, 162, 179, 321, 483, 484, 490, 491, 492, 493, 965):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "folded signature"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_folded_weight_role(self):
        self.functions[162]["signature"]["inputs"][3] = {"Literal": {"UInt": "Usize"}}
        with self.assertRaisesRegex(ValueError, "folded signature"):
            joint_abi.check(self.c)

    def test_folded_weights_slice(self):
        self.functions[179]["signature"]["inputs"][4] = borrow({"Slice": record(5)})
        with self.assertRaisesRegex(ValueError, "folded signature"):
            joint_abi.check(self.c)

    def test_folded_proof_depth(self):
        self.types[185]["kind"]["Struct"][2]["ty"] = record(24)
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_folded_zero_proof(self):
        self.types[191] = vector(191, record(358))
        with self.assertRaisesRegex(ValueError, "folded zero proofs"):
            joint_abi.check(self.c)

    def test_folded_query_depth(self):
        self.types[203]["kind"]["Enum"][0]["fields"][0]["ty"] = record(149)
        with self.assertRaises(ValueError):
            joint_abi.check(self.c)

    def test_folded_zero_residual(self):
        self.types[360]["kind"]["Enum"][1]["fields"][0]["ty"] = record(583)
        with self.assertRaises(ValueError):
            joint_abi.check(self.c)

    def test_zero_signatures(self):
        for i in (227, 236, 323, 485, 488, 494, 532, 741, 762, 858, 1178, 1256, 1257, 1437,
                  *range(1438, 1451), *range(2041, 2044), *range(2045, 2055), *range(2058, 2061),
                  2538, 2584, 2589, 2590, 2591):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "ZeroCheck signature"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_zero_box_count(self):
        item = joint_abi.args(self.types[809])["types"][0]
        item["Array"][1] = {"kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", "2"]}}}}
        with self.assertRaisesRegex(ValueError, "ZeroCheck query box"):
            joint_abi.check(self.c)

    def test_zero_box_payload(self):
        joint_abi.args(self.types[814])["types"][0] = record(150)
        with self.assertRaisesRegex(ValueError, "ZeroCheck query box"):
            joint_abi.check(self.c)

    def test_zero_allocator(self):
        self.types[19]["def_id"] = 18
        with self.assertRaisesRegex(ValueError, "ZeroCheck allocator"):
            joint_abi.check(self.c)

    def test_zero_callback_argument(self):
        inputs = self.functions[2041]["signature"]["inputs"][1]["Adt"]["generics"]["types"]
        inputs[0] = borrow(record(39))
        with self.assertRaisesRegex(ValueError, "ZeroCheck signature"):
            joint_abi.check(self.c)

    def test_zero_closure_instance(self):
        joint_abi.args(self.types[807])["types"][1] = record(650)
        with self.assertRaisesRegex(ValueError, "ZeroCheck callback"):
            joint_abi.check(self.c)

    def test_zero_closure_borrow(self):
        self.types[807]["kind"]["Struct"][0]["ty"] = borrow(record(541))
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_zero_atomic_observer(self):
        self.functions[2045]["signature"]["inputs"][0]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "ZeroCheck signature"):
            joint_abi.check(self.c)

    def test_zero_append_matrix_reference(self):
        self.functions[2048]["signature"]["inputs"][2] = borrow({"Slice": record(26)})
        with self.assertRaisesRegex(ValueError, "ZeroCheck signature"):
            joint_abi.check(self.c)

    def test_zero_public_equality_input_order(self):
        inputs = self.functions[1447]["signature"]["inputs"]
        inputs[1], inputs[2] = inputs[2], inputs[1]
        with self.assertRaisesRegex(ValueError, "ZeroCheck signature"):
            joint_abi.check(self.c)

    def test_zero_packed_subclaim(self):
        self.types[804]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_zero_reduction_payload(self):
        self.types[803]["kind"]["Enum"][0]["fields"][0]["ty"] = pair(record(150), record(26))
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_zero_challenge_error(self):
        self.types[979]["kind"]["Enum"][1]["fields"][0]["ty"] = record(372)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_zero_branch_residual(self):
        self.types[805]["kind"]["Enum"][1]["fields"][0]["ty"] = record(583)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_zero_shape_error_function(self):
        fn = self.functions[2050]["signature"]["inputs"][1]["FnDef"]
        fn["skip_binder"]["kind"]["Fun"]["Regular"] = 1654
        with self.assertRaisesRegex(ValueError, "ZeroCheck signature"):
            joint_abi.check(self.c)

    def test_extraction_signatures(self):
        for i in (326, 409, 413, 416, 844, 945, 973, 974, 975, 976, 977, 978, 979, 1093, 1754):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "extraction signature"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_extraction_factor_query(self):
        self.functions[977]["signature"]["inputs"][6] = borrow({"Slice": record(5)})
        with self.assertRaisesRegex(ValueError, "extraction signature"):
            joint_abi.check(self.c)

    def test_extraction_shape_terms(self):
        self.types[269] = vector(269, pair(record(5), record(26)))
        with self.assertRaisesRegex(ValueError, "extraction terms"):
            joint_abi.check(self.c)

    def test_extraction_subclaim_order(self):
        fields = self.types[333]["kind"]["Struct"]
        fields[1], fields[2] = fields[2], fields[1]
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_extraction_closure_transcript(self):
        self.types[650]["kind"]["Struct"][0]["ty"] = borrow(record(39))
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_extraction_check_error(self):
        self.types[339]["kind"]["Enum"][1]["fields"][0]["ty"] = record(183)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_claim_method_identity(self):
        for i in (169, 192, 980, 981, 982, 983, 1094, 1095, 1096, 1097):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "switch claim signature"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_claim_assembly_dimensions(self):
        args = self.functions[192]["signature"]["inputs"]
        args[7], args[8] = args[8], args[7]
        with self.assertRaisesRegex(ValueError, "switch claim signature"):
            joint_abi.check(self.c)

    def test_claim_registry_element(self):
        self.types[170] = vector(170, record(176))
        with self.assertRaisesRegex(ValueError, "claim vector"):
            joint_abi.check(self.c)

    def test_claim_result_payload(self):
        self.types[213]["kind"]["Enum"][1]["fields"][0]["ty"] = record(183)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_point_method_identity(self):
        for i in (73, 109, 287, 324, 325, 486, 489, 495, 520, 584, 587, 602, 604, 756, 952,
                  955, 956, 1081, 1082, 1083, 1084, 1154, 1155, 1643, 1644, 1650, 1651,
                  1652, 1653, 1654, 1768, 2392):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "point signature"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_point_challenge_label(self):
        self.functions[486]["signature"]["inputs"][1] = borrow({"Slice": record(5)})
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_query_context_conversion(self):
        self.functions[1643]["signature"]["inputs"][1] = self.functions[1653]["signature"]["inputs"][1]
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_query_context_branch(self):
        self.types[898]["kind"]["Enum"][0]["fields"][0]["ty"] = record(279)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_query_table_index(self):
        self.functions[2392]["signature"]["output"] = borrow(record(639))
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_query_grid_append(self):
        self.functions[495]["signature"]["inputs"] = self.functions[604]["signature"]["inputs"]
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_query_digit_rank(self):
        self.functions[520]["signature"]["inputs"] = self.functions[756]["signature"]["inputs"]
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_point_mutable_vec(self):
        self.functions[604]["signature"]["inputs"][0] = borrow(record(149))
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_point_error_mapping(self):
        fn = self.functions[1653]["signature"]["inputs"][1]["FnDef"]
        fn["skip_binder"]["kind"]["Fun"]["Regular"] = 952
        with self.assertRaisesRegex(ValueError, "point signature"):
            joint_abi.check(self.c)

    def test_point_result_error(self):
        self.types[402]["kind"]["Enum"][1]["fields"][0]["ty"] = record(183)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_point_visitor_capture(self):
        self.types[647]["kind"]["Struct"][0]["ty"] = borrow(record(39))
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_point_grid(self):
        self.types[148] = vector(148, record(150))
        with self.assertRaisesRegex(ValueError, "point grid"):
            joint_abi.check(self.c)

    def test_range_next_name(self):
        self.functions[158]["item_meta"]["name"] = self.functions[177]["item_meta"]["name"]
        with self.assertRaisesRegex(ValueError, "iterator step"):
            joint_abi.check(self.c)

    def test_single_read_identity(self):
        for i in (77, 78, 80, 86, 97, 291, 947):
            with self.subTest(function=i):
                self.functions[i]["def_id"] = i + 1
                with self.assertRaisesRegex(ValueError, "single-gate read"):
                    joint_abi.check(self.c)
                self.functions[i]["def_id"] = i

    def test_single_coefficient_slice(self):
        self.functions[97]["signature"]["output"] = borrow({"Slice": record(77)})
        with self.assertRaisesRegex(ValueError, "single-gate read"):
            joint_abi.check(self.c)

    def test_single_input_binder(self):
        self.functions[946]["signature"]["inputs"][-1] = borrow({"Slice": record(5)})
        with self.assertRaisesRegex(ValueError, "key-switch input binder"):
            joint_abi.check(self.c)

    def test_parameter_receiver(self):
        self.functions[22]["signature"]["inputs"][0] = borrow(record(1))
        with self.assertRaisesRegex(ValueError, "parameters signature"):
            joint_abi.check(self.c)

    def test_parameter_order(self):
        fields = self.types[43]["kind"]["Struct"]
        fields[0], fields[1] = fields[1], fields[0]
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_parameter_array_size(self):
        size = self.types[43]["kind"]["Struct"][6]["ty"]["Array"][1]
        size["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "3"
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_parameter_array_borrow(self):
        self.types[43]["kind"]["Struct"][6]["ty"]["Array"][0]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "expected a shared reference"):
            joint_abi.check(self.c)

    def test_final_parameters(self):
        self.types[91]["kind"]["Struct"][2]["ty"] = record(1)
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_roster_column_order(self):
        self.types[136]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_deferred_root_reference(self):
        self.functions[454]["signature"]["inputs"][2] = borrow({"Slice": record(70)})
        with self.assertRaisesRegex(ValueError, "deferred signature"):
            joint_abi.check(self.c)

    def test_deferred_root_mutable(self):
        roots = self.functions[140]["signature"]["inputs"][2]
        roots["Ref"][1]["Slice"]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "shared reference"):
            joint_abi.check(self.c)

    def test_deferred_transcript(self):
        self.functions[454]["signature"]["inputs"][1] = borrow(record(39))
        with self.assertRaisesRegex(ValueError, "reference"):
            joint_abi.check(self.c)

    def test_deferred_layout_option(self):
        self.functions[148]["signature"]["inputs"][4] = record(353)
        with self.assertRaisesRegex(ValueError, "deferred signature"):
            joint_abi.check(self.c)

    def test_deferred_proof(self):
        self.functions[140]["signature"]["inputs"][-1] = borrow(record(22))
        with self.assertRaisesRegex(ValueError, "deferred signature"):
            joint_abi.check(self.c)

    def test_deferred_queries(self):
        self.types[171]["kind"]["Struct"][1]["ty"] = record(26)
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_deferred_query_field(self):
        instance = self.types[268]["item_meta"]["name"][-1]["Instantiated"]
        instance["skip_binder"]["types"] = [record(7)]
        with self.assertRaisesRegex(ValueError, "deferred query matrix"):
            joint_abi.check(self.c)

    def test_deferred_layout_fields(self):
        self.types[176]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_schedule_scalars(self):
        args = self.functions[142]["signature"]["inputs"]
        args[4], args[5] = args[5], args[4]
        with self.assertRaisesRegex(ValueError, "schedule signature"):
            joint_abi.check(self.c)

    def test_schedule_slices(self):
        args = self.functions[142]["signature"]["inputs"]
        args[9], args[10] = args[10], args[9]
        with self.assertRaisesRegex(ValueError, "schedule signature"):
            joint_abi.check(self.c)

    def test_schedule_tuple(self):
        result = self.types[180]["kind"]["Enum"][0]["fields"][0]["ty"]
        result["Adt"]["generics"]["types"].reverse()
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_schedule_lift_receiver(self):
        self.functions[129]["signature"]["inputs"][0] = borrow(record(16))
        with self.assertRaisesRegex(ValueError, "schedule signature"):
            joint_abi.check(self.c)

    def test_roster_borrow(self):
        self.types[174] = vector(174, record(70))
        with self.assertRaisesRegex(ValueError, "roster vector"):
            joint_abi.check(self.c)

    def test_roster_mutable(self):
        self.functions[353]["signature"]["inputs"][0]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "shared reference"):
            joint_abi.check(self.c)

    def test_roster_result(self):
        self.types[217]["kind"]["Enum"][0]["fields"][0]["ty"] = record(77)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_roster_option(self):
        self.functions[195]["signature"]["inputs"][3] = record(175)
        with self.assertRaisesRegex(ValueError, "roster signature"):
            joint_abi.check(self.c)

    def test_converted_statement_field_order(self):
        fields = self.types[49]["kind"]["Struct"]
        fields[0], fields[2] = fields[2], fields[0]
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_wire_error_tag(self):
        variants = self.types[59]["kind"]["Enum"]
        variants[2]["discriminant"]["Scalar"]["Signed"][1] = "3"
        with self.assertRaisesRegex(ValueError, "setup tag"):
            joint_abi.check(self.c)

    def test_adapter_result_type(self):
        for result in (51, 60):
            with self.subTest(result=result):
                field = self.types[result]["kind"]["Enum"][0]["fields"][0]
                saved = field["ty"]
                field["ty"] = record(26)
                with self.assertRaisesRegex(ValueError, "setup payload"):
                    joint_abi.check(self.c)
                field["ty"] = saved

    def test_swapped_callback(self):
        self.functions[569]["signature"]["inputs"][1] = record(390)
        with self.assertRaisesRegex(ValueError, "predicate receiver"):
            joint_abi.check(self.c)

    def test_callback_borrow(self):
        self.functions[1105]["signature"]["inputs"][0]["Ref"][2] = "Shared"
        with self.assertRaisesRegex(ValueError, "preflight reference"):
            joint_abi.check(self.c)

    def test_row_type(self):
        args = self.functions[1107]["signature"]["inputs"][1]["Adt"]["generics"]
        args["types"][0] = borrow(record(77))
        with self.assertRaisesRegex(ValueError, "predicate row"):
            joint_abi.check(self.c)

    def test_capture(self):
        self.types[389]["kind"]["Struct"][0]["ty"] = borrow(record(243))
        with self.assertRaisesRegex(ValueError, "predicate capture"):
            joint_abi.check(self.c)

    def test_next_effect(self):
        self.functions[177]["signature"]["inputs"][0]["Ref"][2] = "Shared"
        with self.assertRaisesRegex(ValueError, "preflight reference"):
            joint_abi.check(self.c)

    def test_iterator_tag(self):
        self.types[199]["kind"]["Enum"][1]["discriminant"]["Scalar"]["Signed"][1] = "0"
        with self.assertRaisesRegex(ValueError, "row option tag"):
            joint_abi.check(self.c)

    def test_validate_values_receiver(self):
        self.functions[74]["signature"]["inputs"][0] = borrow(record(16))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            joint_abi.check(self.c)

    def test_missing_projection(self):
        self.types[20]["kind"]["Struct"].pop()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            joint_abi.check(self.c)

    def test_substituted_code(self):
        self.types[17]["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"][0] = "other"
        with self.assertRaisesRegex(ValueError, "projected code instance"):
            joint_abi.check(self.c)

    def test_changed_lift_payload(self):
        self.types[61]["kind"]["Enum"][1]["fields"][0]["ty"] = record(237)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_dropped_digest(self):
        array = self.types[66]["kind"]["Enum"][1]["fields"][0]["ty"]["Array"]
        array[1]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "1"
        with self.assertRaisesRegex(ValueError, "setup payload"):
            joint_abi.check(self.c)

    def test_changed_ok_tag(self):
        self.types[9]["kind"]["Enum"][0]["discriminant"]["Scalar"]["Signed"][1] = "1"
        with self.assertRaisesRegex(ValueError, "result tag"):
            joint_abi.check(self.c)

    def test_wired_alias(self):
        self.functions[7]["signature"]["inputs"][3] = borrow(record(13))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            joint_abi.check(self.c)

    def test_slice_as_record(self):
        self.functions[2]["signature"]["inputs"][2] = borrow(record(4))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            joint_abi.check(self.c)

    def test_illegal_mutable_statement(self):
        self.types[4]["kind"]["Struct"][4]["ty"]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "shared reference"):
            joint_abi.check(self.c)

    def test_bad_wire(self):
        self.types[54]["kind"]["Enum"][1]["name"] = "GateInput"
        with self.assertRaisesRegex(ValueError, "reference tag"):
            joint_abi.check(self.c)


class EntryTest(unittest.TestCase):
    def setUp(self):
        unit = {"Adt": {"id": "Tuple", "generics": {"types": []}}}
        self.variants = [variant(0, "Ok", unit), variant(1, "Err", record(11))]
        self.types = {10: declaration(10, "core::result::Result", {"Enum": self.variants})}
        for i, (name, fields) in entry_abi.RECORDS.items():
            self.types[i] = declaration(i, name, {"Struct": [{"name": n} for n in fields]})
        self.types[13]["kind"]["Struct"][0]["ty"] = borrow(record(0))
        self.types[13]["kind"]["Struct"][1]["ty"] = record(50)
        setup_types(self.types)
        for i, f in enumerate(self.types[6]["kind"]["Struct"]):
            f["ty"] = record(2) if i % 2 else borrow({"Slice": record(2)})
        usize = {"Literal": {"UInt": "Usize"}}
        self.types[19] = vector(19, record(2))
        self.types[58] = vector(58, pair(record(19), record(2)))
        self.types[59] = vector(59, pair(record(60), record(60)))
        self.types[61] = vector(61, usize)
        self.wires = [variant(0, "ProgramInput", usize), variant(1, "GateOutput", usize)]
        self.types[60] = declaration(60, entry_abi.PUBLIC + "WireRef", {"Enum": self.wires})
        for f, i in zip(self.types[16]["kind"]["Struct"], (58, 59, 61, 58), strict=True):
            f["ty"] = record(i)
        self.c = SimpleNamespace(resolve=lambda ty: ty, types=self.types, ty_name=lambda x: x)
        self.functions = {}
        for suffix, (target, stmt, proof) in entry_abi.SURFACES.items():
            arg = {"Slice": record(6)} if isinstance(stmt, tuple) else record(stmt)
            for name in (target, "call" + suffix, "serve" + suffix, "callReady" + suffix):
                first = [13] if name.startswith(("serve", "callReady")) else [0, 4]
                inputs = [borrow(record(x)) for x in first] + [borrow(arg), borrow(record(proof))]
                self.functions[name] = {"signature": {"inputs": inputs, "output": record(10)}}

    def check(self):
        entry_abi.check(self.c, self.functions)

    def test_supported(self):
        self.check()

    def test_substituted_proof(self):
        self.functions["servePrefix"]["signature"]["inputs"][2] = borrow(record(14))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            self.check()

    def test_slice_as_record(self):
        self.functions["batch16"]["signature"]["inputs"][2] = borrow(record(6))
        with self.assertRaisesRegex(ValueError, "entry arguments"):
            self.check()

    def test_moved_key(self):
        self.functions["callWired"]["signature"]["inputs"][1] = record(4)
        with self.assertRaisesRegex(ValueError, "shared reference"):
            self.check()

    def test_mutable_ready(self):
        self.functions["callReadyDirect"]["signature"]["inputs"][0]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "shared reference"):
            self.check()

    def test_result_substitution(self):
        self.functions["v17"]["signature"]["output"] = record(11)
        with self.assertRaisesRegex(ValueError, "entry return"):
            self.check()

    def test_parameter_count(self):
        count = self.types[50]["kind"]["Struct"][1]["ty"]["Array"][1]
        count["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "7"
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_role_count(self):
        count = self.types[0]["kind"]["Struct"][1]["ty"]["Array"][1]
        count["kind"]["Literal"]["Scalar"]["Unsigned"][1] = "5"
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_configuration_width(self):
        self.types[53]["kind"]["Struct"][2]["ty"] = {"Literal": {"UInt": "Usize"}}
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_reordered_switching(self):
        self.types[72]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_embedded_commitment(self):
        self.types[73]["kind"]["Enum"][1]["fields"][0]["ty"] = record(5)
        with self.assertRaisesRegex(ValueError, "setup payload"):
            self.check()

    def test_backend_discriminant(self):
        self.types[263]["kind"]["Enum"][5]["discriminant"]["Scalar"]["Signed"][1] = "4"
        with self.assertRaisesRegex(ValueError, "setup tag"):
            self.check()

    def test_owned_suite(self):
        self.types[23]["kind"]["Struct"][5]["ty"] = record(18)
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_mutable_suite(self):
        self.types[4]["kind"]["Struct"][1]["ty"]["Ref"][2] = "Mut"
        with self.assertRaisesRegex(ValueError, "suite reference"):
            self.check()

    def test_basis_vector(self):
        self.types[1]["kind"]["Struct"][5]["ty"] = record(61)
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_marker_contents(self):
        self.types[262]["kind"]["Struct"].append({"name": "extra", "ty": record(5)})
        with self.assertRaisesRegex(ValueError, "setup fields"):
            self.check()

    def test_ready_fields(self):
        self.types[13]["kind"]["Struct"][1]["ty"] = record(4)
        with self.assertRaisesRegex(ValueError, "prepared fields"):
            self.check()

    def test_program_order(self):
        self.types[16]["kind"]["Struct"].reverse()
        with self.assertRaisesRegex(ValueError, "field order"):
            self.check()

    def test_coefficient_slice(self):
        self.types[6]["kind"]["Struct"][2]["ty"] = borrow(record(2))
        with self.assertRaisesRegex(ValueError, "coefficient slice"):
            self.check()

    def test_wire_size(self):
        self.wires[0]["fields"][0]["ty"] = {"Literal": {"UInt": "U32"}}
        with self.assertRaisesRegex(ValueError, "reference index"):
            self.check()

    def test_gate_variant(self):
        self.wires[1]["discriminant"]["Scalar"]["Signed"][1] = "0"
        with self.assertRaisesRegex(ValueError, "reference tag"):
            self.check()

    def test_ciphertext_pair(self):
        self.types[58] = vector(58, pair(record(19), record(3)))
        with self.assertRaisesRegex(ValueError, "ciphertext coefficients"):
            self.check()

    def test_success_tag(self):
        self.variants[0]["discriminant"]["Scalar"]["Signed"][1] = "1"
        with self.assertRaisesRegex(ValueError, "result tag"):
            self.check()

    def test_non_unit_payload(self):
        self.variants[0]["fields"][0]["ty"]["Adt"]["generics"]["types"].append(record(7))
        with self.assertRaisesRegex(ValueError, "expected unit"):
            self.check()

    def test_error_payload(self):
        self.variants[1]["fields"][0]["ty"] = record(10)
        with self.assertRaisesRegex(ValueError, "result payload"):
            self.check()

    def test_primitive_declaration(self):
        self.types[47] = declaration(47, "algebra::goldilocks::Goldilocks", "Opaque")
        with self.assertRaisesRegex(ValueError, "Goldilocks declaration"):
            proof_memory.Writers(self.c, None).kind(record(47))

    def test_misindexed_type(self):
        self.types[77] = declaration(5, "pcs::utils::hash::Digest512", {})
        with self.assertRaisesRegex(ValueError, "misindexed proof declaration"):
            proof_memory.Writers(self.c, None).kind(record(77))

    def test_marker_storage(self):
        self.types[37] = declaration(37, "core::marker::PhantomData", {"Struct": [record(11)]})
        with self.assertRaisesRegex(ValueError, "proof marker"):
            proof_memory.Writers(self.c, None).kind(record(37))


class ScalarTest(unittest.TestCase):
    gold = "pub struct Goldilocks(u64);"
    extension = "pub struct BinomialExtensionField<F, const D: usize> { pub(crate) value: [F; D], }"

    def test_supported(self):
        entry_abi.check_scalars(self.gold, self.extension)

    def test_changed_width(self):
        with self.assertRaisesRegex(ValueError, "Goldilocks storage"):
            entry_abi.check_scalars(self.gold.replace("64", "32"), self.extension)

    def test_extra_field(self):
        with self.assertRaisesRegex(ValueError, "extension storage"):
            entry_abi.check_scalars(self.gold, self.extension.replace("}", "extra: u32, }"))


if __name__ == "__main__":
    unittest.main()
