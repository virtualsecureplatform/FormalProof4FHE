"""Extract operations on independent local words in the release verifier."""
from typing import NamedTuple

from . import assertions, mir
from .assertions import BOOL, USIZE
from .project import local, reachable, require


COMPARE = {"Lt": "lt", "Le": "le", "Gt": "gt", "Ge": "ge", "Eq": "eq", "Ne": "ne"}
INTEGER = {"BitAnd": "band", "BitOr": "bor"}
MODES = {"Add": ("Wrap", "add"), "Sub": ("Wrap", "sub"), "Mul": ("Wrap", "mul"),
         "Shl": ("Wrap", "shl"), "Div": ("UB", "div"), "Rem": ("UB", "rem")}


class Write(NamedTuple):
    ordinal: int
    slot: int
    op: str
    args: tuple

    def reads(self):
        return [n for form, n in self.args if form == "reg"]


def operand(c, f, arg):
    if set(arg) == {"Const"}:
        return assertions.operand(c, f, arg) if c.resolve(arg["Const"]["ty"]) == USIZE else None
    if set(arg) not in ({"Move"}, {"Copy"}):
        return None
    place = next(iter(arg.values()))
    if local(place) is None or c.resolve(place["ty"]) != USIZE:
        return None
    return "reg", assertions.local(c, f, place, USIZE)


def assignment(c, f, st, ordinal):
    """Leave projections, other scalar types and nonlocal writes to the caller."""
    if "Assign" not in st["kind"]:
        return None
    lhs, value = st["kind"]["Assign"]
    ty = c.resolve(lhs["ty"])
    if local(lhs) is None or ty not in (BOOL, USIZE):
        return None
    d = assertions.local(c, f, lhs, ty)
    if set(value) == {"Use"} and set(value["Use"][0]) == {"Const"}:
        arg = value["Use"][0]
        require(c.resolve(arg["Const"]["ty"]) == ty, f.key, d, "word constant type")
        if ty == BOOL:
            k = arg["Const"]["kind"].get("Literal", {}).get("Bool")
            require(type(k) is bool, f.key, d, "Boolean constant")
            return Write(ordinal, d, "literal", (("literal", int(k)),))
        return Write(ordinal, d, "literal", (operand(c, f, arg),))
    if set(value) != {"BinaryOp"}:
        return None
    raw, x, y = value["BinaryOp"]
    left, right = operand(c, f, x), operand(c, f, y)
    if left is None or right is None:
        return None
    if isinstance(raw, str):
        op = (COMPARE if ty == BOOL else INTEGER).get(raw)
        require(op is not None, f.key, d, "word operation", raw, ty)
    else:
        require(ty == USIZE and len(raw) == 1 and next(iter(raw)) in MODES,
                f.key, d, "arithmetic operation", raw, ty)
        mode, op = MODES[next(iter(raw))]
        require(next(iter(raw.values())) == mode, f.key, d, "overflow mode", raw)
    return Write(ordinal, d, op, (left, right))


def driver(key, rounds, j):
    """These branch tests already have installed calculations."""
    return ((rounds and j == 22) or (key == "slotDigests" and j == 7) or
            (key in {"knownLoop", "extractLoop", "rotationLoop", "drawRows"} and j == 3) or
            (key in {"helper92", "helper105"} and j in {0, 1}) or
            (key in {"helper39", "helper54"} and j == 0))


def inventory(c, f, sel, switches, rounds):
    producers, _, _, views = switches
    blocks = {}
    for j in reachable(f):
        if driver(f.key, rounds, j):
            continue
        ordinal, rows = 0, []
        statements = f.blocks[j]["statements"]
        for n, st in enumerate(statements):
            if not mir.statement(c, st, None):
                continue
            if n + 1 == len(statements) and j in sel and sel[j][2] in {"mir::version", "mir::dimension"}:
                break
            row = assignment(c, f, st, ordinal)
            if row is not None and row.slot not in views and (j, ordinal) not in producers:
                require(all(src not in views for src in row.reads()), f.key, j, ordinal, "word view")
                rows.append(row)
            ordinal += 1
        if rows:
            blocks[j] = rows
    return blocks


def inputs(c, f, decl):
    """Identify usize parameters by Rust signature and MIR local number."""
    signature = decl["signature"]["inputs"]
    require(len(signature) == f.arity and f.arity < len(f.locals), f.key, "word input arity")
    result = []
    for i, ty in enumerate(signature, 1):
        scalar = c.resolve(ty) == USIZE
        require(scalar == (c.resolve(f.locals[i]["ty"]) == USIZE), f.key, i, "word input type")
        if scalar:
            result.append(i)
    return result

def generate(tables, parts):
    def render(row):
        if row.op == "literal":
            value = ".constant " + str(row.args[0][1])
        else:
            value = ".binary ." + row.op + "".join(f" (.{k} {n})" for k, n in row.args)
        return f"⟨{row.ordinal},{row.slot},{value}⟩"

    lines = [
        "module", "public import " + mir.NS + ".Assertions", "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace " + mir.NS + ".Words", "", "open Assertions (Operand)", "",
        "inductive Op", "  | add | sub | mul | shl | div | rem | band | bor",
        "  | lt | le | gt | ge | eq | ne", "  deriving DecidableEq", "",
        "inductive Expr", "  | constant (n : Nat)",
        "  | binary (op : Op) (x y : Operand)", "  deriving DecidableEq", "",
        "structure Write where", "  ordinal : Nat", "  slot : Nat", "  value : Expr", "",
        "set_option maxRecDepth 30000", "set_option maxHeartbeats 20000000", "",
    ]
    for f, *_ in parts:
        if not tables[f.key]:
            continue
        lines.append(f"def {f.key} : Nat → List Write")
        for j, rows in tables[f.key].items():
            lines.append(f"  | {j} => [" + ",\n          ".join(map(render, rows)) + "]")
        lines.extend(["  | _ => []", ""])
    lines.append("def writes : Nat → Nat → List Write")
    for i, (f, *_) in enumerate(parts):
        if tables[f.key]:
            lines.append(f"  | {i} => {f.key}")
    lines.extend(["  | _ => fun _ => []", "", "end " + mir.NS + ".Words", ""])
    return "\n".join(lines)
