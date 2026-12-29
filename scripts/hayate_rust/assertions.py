"""Read compiler checks from the comparison actually moved into Assert.

The panic payload may mention a different local after copy propagation.
Only use its variant to identify the check. The last assignment gives
both tested operands and the predicate that controls normal execution.
"""
from typing import NamedTuple

from . import mir
from .project import reachable, require


BOOL = {"Literal": "Bool"}
USIZE = {"Literal": {"UInt": "Usize"}}
KINDS = {"BoundsCheck": "bound", "DivisionByZero": "division", "RemainderByZero": "remainder"}


class Test(NamedTuple):
    number: int
    ordinal: int
    target: int
    slot: int
    kind: str
    left: tuple
    right: tuple


def local(c, f, place, ty):
    d = place["kind"].get("Local")
    require(type(d) is int and 0 <= d < len(f.locals)
            and place["kind"] == {"Local": d}, f.key, "assertion local", place)
    require(c.resolve(place["ty"]) == ty == c.resolve(f.locals[d]["ty"]),
            f.key, d, "assertion type", ty)
    return d


def operand(c, f, op):
    if set(op) == {"Copy"}:
        return "reg", local(c, f, op["Copy"], USIZE)
    require(set(op) == {"Const"} and c.resolve(op["Const"]["ty"]) == USIZE,
            f.key, "assertion operand", op)
    k = op["Const"]["kind"]
    value = k.get("Literal", {}).get("Scalar", {}).get("Unsigned")
    require(isinstance(value, list) and len(value) == 2 and value[0] == "Usize"
            and isinstance(value[1], str) and value[1].isascii() and value[1].isdecimal()
            and int(value[1]) < 2**64, f.key, "assertion literal", k)
    return "literal", int(value[1])


def comparison(c, f, i):
    b = f.blocks[i]
    term = b["terminator"]["kind"]["Assert"]
    check = term["assert"]
    variant = check["check_kind"]
    require(isinstance(variant, dict) and len(variant) == 1 and next(iter(variant)) in KINDS,
            f.key, i, "assertion kind", variant)
    kind = KINDS[next(iter(variant))]
    bounds = kind == "bound"
    require(check["expected"] is bounds and set(check["cond"]) == {"Move"},
            f.key, i, "assertion polarity or condition")
    slot = local(c, f, check["cond"]["Move"], BOOL)
    sts = b["statements"]
    require(sts and "Assign" in sts[-1]["kind"], f.key, i, "missing comparison")
    lhs, rhs = sts[-1]["kind"]["Assign"]
    require(local(c, f, lhs, BOOL) == slot and set(rhs) == {"BinaryOp"},
            f.key, i, "assertion definition")
    op, x, y = rhs["BinaryOp"]
    left, right = operand(c, f, x), operand(c, f, y)
    require((op == "Lt" if bounds else op == "Eq" and right == ("literal", 0)),
            f.key, i, "assertion predicate", op, right)
    ordinal = sum(mir.statement(c, s, None) is not None for s in sts[:-1])
    target = term["target"]
    require(type(target) is int and 0 <= target < len(f.blocks), f.key, i, "assertion target")
    return Test(i, ordinal, target, slot, kind, left, right)


def inventory(c, f):
    return [comparison(c, f, i) for i in reachable(f)
            if "Assert" in f.blocks[i]["terminator"]["kind"]]


def generate(tables, parts):
    def render(t):
        return (f"⟨{t.number},{t.ordinal},{t.target},{t.slot},.{t.kind},"
                f".{t.left[0]} {t.left[1]},.{t.right[0]} {t.right[1]}⟩")

    lines = [
        "module", "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace " + mir.NS + ".Assertions", "",
        "inductive Kind", "  | bound", "  | division", "  | remainder", "",
        "inductive Operand", "  | literal (n : Nat)", "  | reg (d : Nat)", "  deriving DecidableEq", "",
        "structure Test where", "  number : Nat", "  ordinal : Nat", "  target : Nat",
        "  slot : Nat", "  kind : Kind", "  left : Operand", "  right : Operand", "",
        "def tests : Nat → List Test",
    ]
    for i, (f, *_) in enumerate(parts):
        rows = tables[f.key]
        if rows:
            lines.append(f"  | {i} => -- {f.key}")
            lines.append("    [" + ",\n     ".join(map(render, rows)) + "]")
    lines.extend(["  | _ => []", "", "end " + mir.NS + ".Assertions", ""])
    return "\n".join(lines)
