"""Goldilocks plan construction and forward transform in the locked concrete-ntt and pulp dependencies."""

from copy import deepcopy
import json

from .foreign import rust_type
from .project import path, reachable, require


GROUPS = {
    "PrimeNew": {"primeNew": 881},
    "PrimeInit": {"primeInit": 913, "rootTest": 928, "reverseIndex": 930, "bitReverse": 935, "rootRead": 885},
    "PrimeRoot": {"findRoot": 934},
    "PrimeDiv": {"divNew": 902, "divRem": 733, "getDivisor": 968},
    "PrimeGate": {"isPrime": 903},
    "PrimeExponent": {"expMod": 914, "mulMod": 936, "roundTest": 932},
    "PrimeSearch": {"splitOrder": 973, "nonSquare": 974, "squareRoot": 975},
    "PrimeWideMul": {"wrapWideMul": 804, "fullProduct": 805, "wideTimes": 833, "mulCarry": 863},
    "PrimeWidePlus": {"wrapWidePlus": 834, "fullPlus": 864, "adc": 886},
    "PrimeDivide": {"wideDivide": 931, "joinDigits": 966, "maximum": 967},
    "PrimeOps": {
        "avxPlus": 808, "avxMinus": 809, "avxXor": 865, "avxAnd": 876, "avxAndNot": 879,
        "avxSplat": 848, "avxRight": 877, "avxLeft": 878
    },
    "PrimeSelect": {
        "avxGreater": 835, "avxSigned": 867, "avxBlend": 836
    },
    "PrimeWide": {
        "wideFour": 807, "solinasTimes": 857
    },
    "PrimeLinear": {
        "solinasPlus": 858, "solinasMinus": 859
    },
    "PrimeGather": {
        "permute2": 945, "interleave2": 948, "permute1": 954, "interleave1": 955
    },
    "PrimeScalar": {
        "singlePlus": 712, "singleMinus": 713, "singleTimes": 711
    },
    "PrimeScalarLoop": {
        "plainDepth": 624, "plainBreadth": 710
    },
    "PrimeDepth": {
        "fourDepth": 818, "fourDepthEntry": 623
    },
    "PrimeBreadth": {
        "fourBreadth": 925, "fourBreadthEntry": 856
    },
    "PrimeVectorize": {
        "packDepth": 709, "packBreadth": 875, "fastDepth": 761, "fastBreadth": 900,
        "directDepth": 760, "directBreadth": 899
    },
    "PrimeFeature": {"v3Try": 614, "makeV3": 616},
    "PrimeEntry": {
        "fwdCount": 581, "fwdPlan": 546, "simdTry": 582, "fwdFour": 589, "fwdOne": 590,
        "readSimd": 680, "primeThreshold": 732
    },
}
BODIES = {name: i for group in GROUPS.values() for name, i in group.items()}
U4, I4, M4 = "pulp::u64x4", "pulp::i64x4", "pulp::m64x4"
REGISTER = "core::core_arch::x86::__m256i"
VIEWS = {(x, REGISTER) for x in (U4, I4, M4)} | {(REGISTER, U4), (REGISTER, M4), (U4, I4)}


def bit_view(c, lhs, op, operand):
    """Only the identity on the bits of a register or a single 64-bit lane."""
    require(len(operand) == 1 and set(operand) <= {"Move", "Copy", "Const"}, "prime operand")
    src = next(iter(operand.values()))["ty"]
    dst = lhs["ty"]
    pair = rust_type(c, src), rust_type(c, dst)
    if "Transmute" in op:
        require(pair in VIEWS and tuple(rust_type(c, t) for t in op["Transmute"]) == pair,
                "prime transmute", pair)
    else:
        require(op == {"Scalar": [{"UInt": "U64"}, {"Int": "I64"}]} and pair == ("u64", "i64"),
                "prime scalar cast", pair)
    return pair


VECTORIZE = {"packDepth", "packBreadth"}
UNSAFE = set(range(646, 660)) | {741, 760, 761, 819, 899, 900, 926}


def layout(c, ty, size, align, fields):
    """Pin the layout used when reading the closure through MaybeUninit words."""
    ident = c.resolve(ty)["Adt"]["id"]["Adt"]
    decl = c.mod["type_decls"][ident]
    layouts = decl["layout"]
    require(len(layouts) == 1 and layouts[0]["key"] == "x86_64-unknown-linux-gnu",
            "prime target layout", ident)
    info = layouts[0]["value"]
    variants = info["variant_layouts"]
    require(info["size"] == size and info["align"] == align and not info["uninhabited"] and
            len(variants) == 1 and variants[0]["field_offsets"] == fields and
            not variants[0]["uninhabited"] and not variants[0]["tagger"],
            "prime layout", ident)
    return decl["kind"]


def padded(c, f, lhs, rhs, where, notes):
    """Represent the active Pad field as the same storage as ManuallyDrop.
    Both start at offset zero. The two remaining words are never decoded.
    """
    def ty(i):
        return f.locals[i]["ty"]

    tag, payload = rhs["Aggregate"]
    require(f.key in VECTORIZE and lhs["kind"] == {"Local": 4}
            and c.resolve(lhs["ty"]) == c.resolve(ty(4))
            and tag == {"Adt": [c.resolve(ty(4))["Adt"], None, 0]}
            and len(payload) == 1 and payload[0]["Move"]["kind"] == {"Local": 5}
            and c.resolve(payload[0]["Move"]["ty"]) == c.resolve(ty(5)),
            "prime union initialization", where)
    prefix = "concrete_ntt::prime64::generic_solinas::"
    fields = layout(c, ty(2), 48, 8, [48, 0, 48, 48, 16, 32, 40])["Struct"]
    require([(a["name"], rust_type(c, a["ty"])) for a in fields] == [
        ("simd", "concrete_ntt::V3"), ("data", "&mut [u64]"), ("p", prefix + "Solinas"),
        ("p_div", "()"), ("twid", "&[u64]"), ("recursion_depth", "usize"),
        ("recursion_half", "usize")], "prime closure", f.key)
    layout(c, fields[0]["ty"], 0, 1, [0])
    layout(c, fields[2]["ty"], 0, 1, [])
    union = layout(c, ty(4), 64, 8, [0, 0])["Union"]
    word = "core::mem::maybe_uninit::MaybeUninit<usize>"
    require([v["name"] for v in union] == ["t", "__u"] and
            c.resolve(union[0]["ty"]) == c.resolve(ty(5)) and
            rust_type(c, union[1]["ty"]) == "core::mem::maybe_uninit::MaybeUninit<[usize;8]>" and
            rust_type(c, ty(5)) ==
            "core::mem::manually_drop::ManuallyDrop<" + rust_type(c, ty(2)) + ">" and
            rust_type(c, ty(7)) == "*const " + word and rust_type(c, ty(11)) == word,
            "prime closure fields", f.key)
    layout(c, ty(5), 48, 8, [0])
    layout(c, union[1]["ty"], 64, 8, [0, 0])
    layout(c, ty(11), 8, 8, [0, 0])
    if notes is not None:
        notes.append(f"# {where} Pad 64/8 at offset 0, payload 48/8, fields 48 0 48 48 16 32 40")
    return {"Use": [payload[0], "Yes"]}


def lower(c, f, notes=None):
    """Keep source and destination types checked even for erased bit views."""
    require(f.key in BODIES and f.full_name.startswith(("concrete_ntt::", "pulp::x86::v3::")),
            "unexpected transform helper", f.full_name)
    pads = casts = 0
    out = deepcopy(f)
    for j in reachable(out):
        for k, stmt in enumerate(out.blocks[j]["statements"]):
            assignment = stmt["kind"].get("Assign")
            if not assignment:
                continue
            lhs, rhs = assignment
            where = f"{f.key} b{j}.{k}"
            if "Aggregate" in rhs and "Adt" in rhs["Aggregate"][0] and (
                    rhs["Aggregate"][0]["Adt"][2] is not None):
                assignment[1] = padded(c, f, lhs, rhs, where, notes)
                pads += 1
                continue
            if "UnaryOp" in rhs:
                op, operand = rhs["UnaryOp"]
                if "Cast" not in op:
                    continue
                cast = op["Cast"]
                if "RawPtr" in cast:
                    src, dst = cast["RawPtr"]
                    require(f.key in VECTORIZE and
                            c.resolve(src) == c.resolve(operand["Move"]["ty"]) and
                            c.resolve(dst) == c.resolve(lhs["ty"]) and
                            rust_type(c, src) == "*const " + rust_type(c, f.locals[4]["ty"]) and
                            rust_type(c, dst) == "*const core::mem::maybe_uninit::MaybeUninit<usize>",
                            "vectorize pointer cast", where)
                    casts += 1
                    continue
                if "Transmute" not in cast and "Int" not in cast.get("Scalar", [{}, {}])[1]:
                    continue
                pair = bit_view(c, lhs, cast, operand)
                assignment[1] = {"Use": [operand, "No"]}
                if notes is not None:
                    notes.append(f"# {where} bit view {pair[0]} -> {pair[1]}")
            if f.key in ("fwdPlan", "primeNew", "wrapWideMul", "mulCarry") and "BinaryOp" in rhs:
                op, _, count = rhs["BinaryOp"]
                if op in ({"Shl": "Wrap"}, {"Shr": "Wrap"}):
                    if "Const" not in count:
                        continue
                    shift = count["Const"]
                    tag, n = shift["kind"]["Literal"]["Scalar"]["Signed"]
                    expected = {"fwdPlan": ("62", "63"), "primeNew": ("63",),
                                "wrapWideMul": ("64",), "mulCarry": ("64",)}
                    require(tag == "I32" and n in expected[f.key] and
                            c.resolve(shift["ty"]) == {"Literal": {"Int": "I32"}},
                            "review transform shift", where)
                    shift["kind"]["Literal"]["Scalar"] = {"Unsigned": ["U32", n]}
                    if notes is not None:
                        notes.append(f"# {where} nonnegative shift {n}i32")
    if f.key == "divNew":
        diagnostic = out.blocks[1]["terminator"]["kind"]["Assert"]["assert"]["check_kind"]
        constant = diagnostic["DivisionByZero"]["Const"]
        require(constant == out.blocks[4]["statements"][0]["kind"]["Assign"][1]["BinaryOp"][1]["Copy"]
                and constant["kind"]["Global"]["id"] == 193, "division diagnostic")
        diagnostic["DivisionByZero"] = {"Copy": constant}
        if notes is not None:
            notes.append("# divNew b1 diagnostic global 193 as copy")
    if f.key in VECTORIZE:
        require(pads == casts == 1, "expected one Pad and pointer cast", f.key)
    return out


def fingerprint(c, d, rust):
    """Fingerprint the original dependency MIR, before erasure of any views."""
    def clean(t):
        if isinstance(t, list):
            return [clean(v) for v in t]
        if isinstance(t, dict):
            return {k: clean(v) for k, v in t.items() if k not in ("span", "comments_before")}
        return t

    return json.dumps(clean(d["body"]), sort_keys=True, separators=(",", ":"))


def initializer(c, idx, target, full, ty):
    glob = c.mod["global_decls"][idx]
    fn, args = glob["value"]["kind"]["Call"]
    d = c.functions[target]
    sig = d["signature"]
    require(not args and fn["kind"] == {"Fun": {"Regular": target}} and
            path(d) == path(glob) == full and not sig["inputs"] and
            rust_type(c, sig["output"]) == rust_type(c, glob["ty"]) == ty,
            "prime constant", idx)
    return d["body"]["Unstructured"]["body"]


def constant(ty, value):
    tag = "Signed" if ty.startswith("I") else "Unsigned"
    return {"Const": {"kind": {"Literal": {"Scalar": {tag: [ty, str(value)]}}}}}


def check_modulus(blocks):
    """Check the complete normal path for ((1u128 << 64) - (1u128 << 32) + 1) as u64."""
    def local(i):
        return {"kind": {"Local": i}}

    def part(i, j):
        return {"Move": {"kind": {"Projection": [local(i), {"Field": [{"Tuple": 2}, j]}]}}}

    def strip(x):
        if isinstance(x, list):
            return [strip(v) for v in x]
        if isinstance(x, dict):
            return {k: strip(v) for k, v in x.items() if k != "ty"}
        return x

    def count(i, n):
        return [local(i), {"UnaryOp": [{"Cast": {"Scalar": [{"Int": "I32"}, {"UInt": "U32"}]}},
                                      constant("I32", n)]}]

    def check(i):
        return [local(i + 1), {"BinaryOp": ["Lt", {"Move": local(i)}, constant("U32", 128)]}]

    def shift(i, n):
        return [local(i), {"BinaryOp": [{"Shl": "Wrap"}, constant("U128", 1), constant("I32", n)]}]

    stages = [
        ([count(4, 64), check(4)], {"Move": local(5)}, True),
        ([shift(3, 64), count(7, 32), check(7)], {"Move": local(8)}, True),
        ([shift(6, 32), [local(9), {"BinaryOp": ["SubChecked", {"Copy": local(3)},
                                                {"Copy": local(6)}]}]], part(9, 1), False),
        ([[local(2), {"Use": [part(9, 0), "Yes"]}],
          [local(10), {"BinaryOp": ["AddChecked", {"Copy": local(2)}, constant("U128", 1)]}]],
         part(10, 1), False),
        ([[local(1), {"Use": [part(10, 0), "Yes"]}],
          [local(0), {"UnaryOp": [{"Cast": {"Scalar": [{"UInt": "U128"}, {"UInt": "U64"}]}},
                                  {"Move": local(1)}]}]], None, None),
    ]
    for j, (writes, cond, result) in enumerate(stages):
        block = blocks[2 * j]
        stmts = [s["kind"] for s in block["statements"]]
        require(all(len(s) == 1 and set(s) <= {"StorageLive", "StorageDead", "Assign"}
                    for s in stmts) and
                [strip(s["Assign"]) for s in stmts if "Assign" in s] == writes,
                "modulus assignments", j)
        end = block["terminator"]["kind"]
        if cond is None:
            require(end == "Return", "modulus return")
        else:
            edge = end["Assert"]
            require(edge["target"] == 2 * j + 2 and strip(edge["assert"]["cond"]) == cond
                    and edge["assert"]["expected"] is result, "modulus guard", j)


def check_constants(c, defs):
    name = "concrete_ntt::prime64::"
    check_modulus(initializer(c, 167, 617, name + "generic_solinas::impl::P", "u64"))
    initializer(c, 170, BODIES["primeThreshold"], name + "RECURSION_THRESHOLD", "usize")
    for i, n in [(839, 177), (841, 32), (844, 32), (877, 32), (878, 32), (979, 1),
                 (980, 32), (981, 49), (983, 0), (984, 51), (986, 12)]:
        require(defs[i].definition.endswith(f"<{n}i32>"), "prime immediate", i)


def check_vectorize(c, helpers, resolve):
    """Both calling conventions of vectorize reach the same specialization."""
    def dest(i, j):
        call = c.functions[i]["body"]["Unstructured"]["body"][j]["terminator"]["kind"]["Call"]
        return resolve(c, call["call"]["func"]["Regular"]["kind"])

    for outer, vectorize, slow, fast, body in (
            ("fourDepthEntry", 709, 760, 761, "fourDepth"),
            ("fourBreadthEntry", 875, 899, 900, "fourBreadth")):
        target = BODIES[body]
        require(dest(BODIES[outer], 2) == vectorize and dest(vectorize, 2) == slow and
                dest(vectorize, 13) == fast and dest(slow, 0) == dest(fast, 2) == target,
                "vectorization callback", body)
        require(helpers[vectorize].inputs[1] == helpers[target].inputs[0] and
                helpers[vectorize].output == helpers[target].output == "()",
                "vectorized receiver", body)


def primitive(c, idx, target, ty, name, value_type):
    """Fix the receiver as well as the type of the associated constant."""
    d = c.mod["global_decls"][idx]
    owner = d["item_meta"]["name"][-2]["Impl"]["Ty"]["skip_binder"]
    fn, args = d["value"]["kind"]["Call"]
    sig = c.functions[target]["signature"]
    require(not args and fn["kind"] == {"Fun": {"Regular": target}} and
            path(d) == path(c.functions[target]) == "core::num::impl::" + name and
            rust_type(c, owner) == ty and not sig["inputs"] and
            rust_type(c, d["ty"]) == rust_type(c, sig["output"]) == value_type,
            "review primitive constant", idx)


def plan_fields(c, i, label, fields):
    decl = c.types[i]
    require(path(decl) == label and
            [(f["name"], rust_type(c, f["ty"])) for f in decl["kind"]["Struct"]] == fields,
            "prime record fields", i)


def check_constructor(c, defs, resolve):
    """Fix the exact constructor, mutable captures, reverse iterator and layouts."""
    box = "aligned_vec::ABox<[u64],aligned_vec::ConstAlign<128>>"
    divider = "concrete_ntt::fastdiv::Div64"
    big = "concrete_ntt::u256_impl::u256"
    capture = "concrete_ntt::prime64::impl::try_new::closure"
    plan_fields(c, 224, "concrete_ntt::prime64::Plan", [
        ("root", "u64"), ("root_powers", box), ("root_powers_shoup", box), ("twid", box),
        ("twid_shoup", box), ("inv_twid", box), ("inv_twid_shoup", box),
        ("p", "u64"), ("p_div", divider), ("p_barrett", "u64"), ("big_q", "u64"),
        ("n_inv_mod_p", "u64"), ("n_inv_mod_p_shoup", "u64"),
        ("reverse_lsbs", "alloc::vec::Vec<usize,alloc::alloc::Global>")])
    plan_fields(c, 233, divider, [("double_reciprocal", big), ("single_reciprocal", "u128"),
                                  ("divisor", "u64")])
    plan_fields(c, 239, big, [(f"x{i}", "u64") for i in range(4)])
    plan_fields(c, 352, capture, [(None, "&mut core::option::Option<u64>"),
                                  (None, "&" + divider), (None, "&usize")])
    plan_fields(c, 356, capture + "#1", [(None, "&u32")])
    call = c.functions[BODIES["primeNew"]]["body"]["Unstructured"]["body"][12]
    kind = call["terminator"]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]
    require("Trait" in kind and resolve(c, kind) == BODIES["rootTest"] and
            defs[BODIES["rootTest"]].inputs[0] == "&mut " + capture,
            "review root callback")
    initializer(c, 194, BODIES["maximum"], "concrete_ntt::u256_impl::impl::MAX", big)
    primitive(c, 31, 305, "usize", "BITS", "u32")
    primitive(c, 193, 965, "u128", "MAX", "u128")
    primitive(c, 210, 996, "u64", "BITS", "u32")
    primitive(c, 211, 997, "u64", "MAX", "u64")
