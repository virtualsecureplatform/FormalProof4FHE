"""Bit-preserving ULLBC normalization for the Goldilocks vector helpers.

The SIMD bodies and their mixed dot-product dispatcher use pointer views.
The Lean frame uses a word for each i64 bit pattern and stores byte addresses
independently of their pointee type. The inventory retains the type changes.
"""

from copy import deepcopy

from .foreign import rust_type
from .project import reachable, require


PREFIX = "algebra::goldilocks::simd_avx512::"
GOLD = "algebra::goldilocks::Goldilocks"
X8 = "core::core_arch::x86::__m512i"
POINTERS = {
    ("*const [" + GOLD + ";6]", "*const i64"),
    ("*mut u64", "*mut " + X8),
    ("*const " + GOLD, "*const " + X8),
}


def constants(node):
    if isinstance(node, list):
        for child in node:
            constants(child)
    elif isinstance(node, dict):
        scalar = node.get("Literal", {}).get("Scalar") if isinstance(node.get("Literal"), dict) else None
        if scalar and "Signed" in scalar and scalar["Signed"][0] == "I64":
            _, n = scalar["Signed"]
            require(n.isdecimal() and int(n) < 2**63, "signed vector literal", n)
            node["Literal"]["Scalar"] = {"Unsigned": ["U64", n]}
        else:
            for child in node.values():
                constants(child)


def lower(c, f, notes=None):
    require(f.full_name.startswith(PREFIX), "unexpected SIMD helper", f.full_name)
    views = POINTERS
    if f.full_name == PREFIX + "butterfly_add_sub_inplace_avx512":
        views = views | {("*mut " + GOLD, "*mut " + X8), ("*mut " + X8, "*const " + X8)}
    out = deepcopy(f)
    for j in reachable(out):
        block = out.blocks[j]
        for k, stmt in enumerate(block["statements"]):
            assignment = stmt["kind"].get("Assign")
            if not assignment or "UnaryOp" not in assignment[1]:
                continue
            lhs, rhs = assignment
            op, x = rhs["UnaryOp"]
            here = f"{f.key} b{j}.{k}"
            if op == "Not":
                require(x["Const"]["kind"] == {"Literal": {"Scalar": {"Unsigned": ["Usize", "7"]}}}
                        and rust_type(c, x["Const"]["ty"]) == rust_type(c, lhs["ty"]) == "usize",
                        "unexpected bitwise complement", here)
                x["Const"]["kind"]["Literal"]["Scalar"]["Unsigned"][1] = str(2**64 - 8)
                note = "constant !7usize"
            else:
                cast = op["Cast"]
                if "RawPtr" not in cast and "Scalar" not in cast:
                    continue
                require(len(x) == 1 and set(x) <= {"Move", "Copy"}, "cast operand", here)
                src = next(iter(x.values()))["ty"]
                dst = lhs["ty"]
                types = rust_type(c, src), rust_type(c, dst)
                if "RawPtr" in cast:
                    a, b = cast["RawPtr"]
                    require(types in views and c.resolve(src) == c.resolve(a)
                            and c.resolve(dst) == c.resolve(b), "pointer view", here, types)
                else:
                    require(cast == {"Scalar": [{"UInt": "U64"}, {"Int": "I64"}]}
                            and types == ("u64", "i64"), "vector word cast", here, types)
                note = "bit view " + " -> ".join(types)
            assignment[1] = {"Use": [x, "No"]}
            if notes is not None:
                notes.append(f"# {here} {note}")
        constants(block)
    return out


def base_dispatch(c, f, notes=None):
    """Keep slice data and length through the const-generic row pointer casts.

    The sextic execution only takes the 6-to-6 view. Preserve the guards and
    the other three blocks so that Lean checks the dispatch itself.
    """
    name = "algebra::goldilocks::extension::goldilocks_dot_base_160"
    require(f.full_name == name, "unexpected base dispatcher", f.full_name)
    out = deepcopy(f)
    widths = {31: 3, 37: 4, 43: 5, 50: 6}
    for j in reachable(out):
        for k, stmt in enumerate(out.blocks[j]["statements"]):
            assignment = stmt["kind"].get("Assign")
            if not assignment or "UnaryOp" not in assignment[1]:
                continue
            lhs, rhs = assignment
            op, operand = rhs["UnaryOp"]
            if not isinstance(op, dict) or "RawPtr" not in op.get("Cast", {}):
                continue
            here = f"{f.key} b{j}.{k}"
            require(j in widths and set(operand) == {"Move"}, "row pointer cast", here)
            width = widths.pop(j)
            src, dst = op["Cast"]["RawPtr"]
            require(c.resolve(src) == c.resolve(operand["Move"]["ty"])
                    and c.resolve(dst) == c.resolve(lhs["ty"])
                    and rust_type(c, src) == f"*const [[{GOLD};6]]"
                    and rust_type(c, dst) == f"*const [[{GOLD};{width}]]",
                    "row pointer types", here)
            assignment[1] = {"Use": [operand, "No"]}
            if notes is not None:
                notes.append(f"# {here} slice row view 6 -> {width}")
    require(not widths, "missing row pointer views", widths)
    return out
