"""Match MIR index projections to the operand and length used by Assert."""
from typing import NamedTuple

from . import assertions, mir
from .foreign import type_key
from .project import local, reachable, require, root


class Access(NamedTuple):
    ordinal: int
    index: tuple
    length: tuple


def projections(obj):
    """Walk nested places, including both indices of a two-dimensional access."""
    if isinstance(obj, list):
        for x in obj:
            yield from projections(x)
    elif isinstance(obj, dict):
        if "Projection" in obj:
            base, op = obj["Projection"]
            if isinstance(op, dict) and "Index" in op:
                yield base, op["Index"]
        for x in obj.values():
            yield from projections(x)


def source(stmt):
    return stmt["kind"]["Assign"][1]["Use"][0]["Copy"]


def slot(stmt):
    return local(stmt["kind"]["Assign"][0])


def metadata(c, f, place):
    require(c.resolve(place["ty"]) == assertions.USIZE, f.key, "metadata width")
    base, projection = place["kind"]["Projection"]
    require(projection == "PtrMetadata", f.key, "slice metadata")
    return base


def shared(c, f, place, ty):
    ref = c.resolve(place["ty"])["Ref"]
    d = local(place)
    require(type(d) is int and 0 <= d < len(f.locals)
            and ref[2] == "Shared" and type_key(c, ref[1]) == type_key(c, ty)
            and type_key(c, place["ty"]) == type_key(c, f.locals[d]["ty"]),
            f.key, "slice reference", d)


def same_slice(c, f, before, after, ptr, ref, ty):
    """The table worker reloads the same shared field on the normal edge."""
    shared(c, f, ref, ty)
    if ptr == ref:
        require(all(not (w := mir.statement(c, st, None)) or int(w.split()[1]) != local(ref)
                    for st in after), f.key, "changed slice reference")
        return
    require(len(before) >= 4 and len(after) == 1 and local(ptr) is not None
            and slot(before[-3]) == local(ptr), f.key, "slice pointer")
    pointee, mode = c.resolve(ptr["ty"])["RawPtr"]
    require(mode == "Shared" and type_key(c, pointee) == type_key(c, ty)
            and 0 <= local(ptr) < len(f.locals)
            and type_key(c, ptr["ty"]) == type_key(c, f.locals[local(ptr)]["ty"]),
            f.key, "slice pointer type")
    raw = before[-3]["kind"]["Assign"][1]["RawPtr"]
    old, op = raw["place"]["kind"]["Projection"]
    shared(c, f, old, ty)
    require(op == "Deref" and raw["kind"] == "Shared"
            and metadata(c, f, raw["ptr_metadata"]["Copy"]) == old
            and type_key(c, raw["place"]["ty"]) == type_key(c, ty),
            f.key, "temporary metadata")
    prev, reload = source(before[-4]), source(after[0])
    require(slot(before[-4]) == local(old) and slot(after[0]) == local(ref)
            and prev["kind"] == reload["kind"]
            and type_key(c, prev["ty"]) == type_key(c, old["ty"]) == type_key(c, reload["ty"])
            and type_key(c, reload["ty"]) == type_key(c, ref["ty"]),
            f.key, "reloaded slice")
    require(root(prev) not in {slot(st) for st in before[-4:]}, f.key, "changed slice field")

def access(c, f, b, test, before, base, op):
    require(op["from_end"] is False, f.key, b, "reverse index")
    index = assertions.operand(c, f, op["offset"])
    ty = c.resolve(base["ty"])
    writes = [s for st in before if (s := mir.statement(c, st, None))]
    if "Array" in ty:
        length = assertions.operand(c, f, {"Const": ty["Array"][1]})
        require(length[0] == "literal", f.key, b, "array length")
        if index[0] == "literal":
            require(index[1] < length[1], f.key, b, "constant index")
            return Access(len(writes), index, length)
    else:
        require("Slice" in ty and test is not None, f.key, b, "unprotected slice")
        previous = f.blocks[test.number]["statements"]
        length = "reg", slot(previous[-2])
        require(type(length[1]) is int and 0 <= length[1] < len(f.locals)
                and c.resolve(f.locals[length[1]]["ty"]) == assertions.USIZE,
                f.key, b, "length local")
        ptr = metadata(c, f, source(previous[-2]))
        ref, deref = base["kind"]["Projection"]
        require(deref == "Deref", f.key, b, "slice base")
        same_slice(c, f, previous, before, ptr, ref, base["ty"])
    require(test is not None and test.kind == "bound" and test.left == index and test.right == length,
            f.key, b, "unmatched index", index, length)
    tracked = {d for kind, d in (index, length) if kind == "reg"}
    for w in writes:
        require(w.split()[0] in {".live", ".use", ".other"} and int(w.split()[1]) not in tracked,
                f.key, b, "changed index operands", w)
    return Access(len(writes), index, length)


def inventory(c, f, tests):
    checks = {t.target: t for t in tests}
    require(len(checks) == len(tests), f.key, "shared assertion target")
    blocks = {}
    for b in reachable(f):
        obj = f.blocks[b]
        stmts = obj["statements"]
        require(not list(projections(obj["terminator"]["kind"])), f.key, b, "index in terminator")
        rows = [access(c, f, b, checks.get(b), stmts[:i], base, op)
                for i, st in enumerate(stmts) for base, op in projections(st["kind"])]
        if rows:
            blocks[b] = rows
    return blocks

def generate(tables, parts):
    def render(row):
        return (f"⟨{row.ordinal},.{row.index[0]} {row.index[1]},"
                f".{row.length[0]} {row.length[1]}⟩")

    lines = [
        "module", "public import " + mir.NS + ".Assertions", "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace " + mir.NS + ".Indexing", "", "open Assertions (Operand)", "",
        "/-- Number of executed statements before the access, index and length.",
        "    A place mention and the following loads can use the same check. -/",
        "structure Access where", "  ordinal : Nat", "  index : Operand", "  length : Operand",
        "", "def accesses : Nat → Nat → List Access",
    ]
    for i, (f, *_) in enumerate(parts):
        for j, rows in tables[f.key].items():
            lines.append(f"  | {i}, {j} => [" + ",".join(map(render, rows)) + "]")
    lines.extend(["  | _, _ => []", "", "end " + mir.NS + ".Indexing", ""])
    return "\n".join(lines)
