"""Recognize the release Goldilocks addition shim and lower its two instructions."""

from copy import deepcopy
import re

from . import foreign, ullbc
from .project import path, require


MODULUS = "algebra::modulus::goldilocks::"
SHIM = MODULUS + "add_no_canonicalize_trashing_input"
TEMPLATE = "add {0}, {1}\nsbb {1:e}, {1:e}"
ASSEMBLY = '''core::arch::asm!(
    "add {0}, {1}",
    "sbb {1:e}, {1:e}",
    inlateout(reg) x => res_wrapped,
    inlateout(reg) y => adjustment,
    options(pure, nomem, nostack),
);'''


def check_source(c, d, rust):
    """Charon preserves the template but does not expose the register bindings."""
    span = d["item_meta"]["span"]["data"]
    filename = c.mod["files"][span["file_id"]]["name"]["Local"]
    require(path(d) == SHIM and filename == "algebra/src/modulus/goldilocks/mod.rs",
            "review carry shim")
    text = (rust / filename).read_text()
    begin = span["beg"]["line"] - 1
    lines = text.splitlines()
    end = lines.index("}", begin)
    body = "\n".join(lines[begin:end+1])
    plain = re.sub(r"//[^\n]*", "", body)
    require(plain.count("asm!") == 1 and "".join(ASSEMBLY.split()) in "".join(plain.split()),
            "review Goldilocks asm operands, directions and options")
    return body


def lower(c, f):
    """Use the carry of ADD, then zero-extend the low 32 bits of zero minus carry."""
    require(f.full_name == SHIM and len(f.blocks) == 3 and f.arity == 2,
            "review assembly entry")
    require([v["name"] for v in f.locals] ==
            [None, "x", "y", "res_wrapped", "adjustment", None, None, None, None]
            and all(ullbc.ty(v["ty"]) == "3502" and foreign.rust_type(c, v["ty"]) == "u64"
                    for v in f.locals), "review assembly registers")
    first, last, unwind = f.blocks
    require(first["terminator"]["kind"] == {
        "InlineAsm": {"asm": TEMPLATE, "targets": [1], "on_unwind": 2}}
        and last["terminator"]["kind"] == "Return"
        and unwind["terminator"]["kind"] == {"Abort": "UndefinedBehavior"},
        "review assembly control flow")

    def slot(i):
        return {"kind": {"Local": i}, "ty": {"Deduplicated": 579 if i == 9 else 3502}}

    def use(i):
        return {"Copy": slot(i)}

    def number(n):
        scalar = {"Unsigned": ["U64", str(n)]}
        return {"Const": {"ty": slot(0)["ty"], "kind": {"Literal": {"Scalar": scalar}}}}

    def assign(i, val):
        return {"Assign": [slot(i), val]}

    require([s["kind"] for s in first["statements"]] == [
        {"StorageLive": 0}, {"StorageLive": 3}, {"StorageLive": 4}, {"StorageLive": 5},
        assign(5, {"Use": [use(1), "Yes"]}), {"StorageLive": 6},
        assign(6, {"Use": [use(2), "Yes"]})], "review assembly input copies")
    require(foreign.rust_type(c, slot(9)["ty"]) == "bool", "review carry flag type")
    out = deepcopy(f)
    out.locals.append({"index": 9, "ty": slot(9)["ty"], "name": None})
    flag = {"Cast": {"Scalar": ["Bool", {"UInt": "U64"}]}}
    for step in [
        {"StorageLive": 9},
        assign(3, {"BinaryOp": [{"Add": "Wrap"}, use(5), use(6)]}),
        assign(9, {"BinaryOp": ["Lt", use(3), use(5)]}),
        assign(4, {"UnaryOp": [flag, use(9)]}),
        assign(4, {"BinaryOp": [{"Sub": "Wrap"}, number(0), use(4)]}),
        assign(4, {"BinaryOp": ["BitAnd", use(4), number(2**32 - 1)]}),
        {"StorageDead": 9},
    ]:
        out.blocks[0]["statements"].append({"kind": step})
    out.blocks[0]["terminator"]["kind"] = {"Goto": {"target": 1}}
    return out
