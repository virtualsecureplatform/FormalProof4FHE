"""Link the nested PBS proof to a monomorphized vfhe extraction.

Only crate-local ULLBC symbol numbers change. Check the same renaming,
in both directions, over all bodies. Never renumber a field, variant,
block, local, integer literal or arity, even if it equals a symbol number.
"""
from collections import defaultdict

from . import ullbc
from .foreign import item_name, rust_type
from .project import Function, path, require


def raw(c, d):
    b = d["body"]["Unstructured"]
    f = Function(path(d), path(d), b["body"], b["locals"]["locals"], None,
                 len(d["signature"]["inputs"]))
    return ullbc.body(c, f, d)


def template(c, d):
    """Collect identifiers in traversal order, replacing only symbols by zero."""
    symbols = []

    def record(space, number):
        symbols.append((space, number))
        return 0

    token = ullbc.symbol_map.set(record)
    try:
        return raw(c, d), symbols
    finally:
        ullbc.symbol_map.reset(token)


def identity(c, space, number):
    if space == "type":
        t = c.ids[number]
        if t == {"Literal": {"Int": "Isize"}}:
            return "isize"
        return rust_type(c, t)
    key = {"function": "fun", "adt": "type", "global": "global", "trait": "trait"}[space]
    d = c.mod[key + "_decls"][number]
    return item_name(c, d)


def location(c, d):
    # For dependencies rustc retains the signature span only.
    span = d["item_meta"]["span"]["data"]
    return c.mod["files"][span["file_id"]]["name"], span["beg"]


def link(pcs, callers, modules):
    names = defaultdict(list)
    for d in callers.functions:
        if d and "Unstructured" in d["body"]:
            names[path(d)].append(d)
    relation, inverse = {}, {}
    matched = []
    for entries in modules.values():
        for i, (key, _) in entries.items():
            root = pcs.functions[i]
            code, numbers = template(pcs, root)
            choices = []
            for d in names[path(root)]:
                candidate, other = template(callers, d)
                if candidate == code:
                    choices.append((d, other))
            require(len(choices) == 1, "ambiguous or absent projected body", key)
            d, other = choices[0]
            require(location(pcs, root) == location(callers, d),
                    key, "source position differs between the two extractions")
            for a, b in zip(numbers, other, strict=True):
                require(a[0] == b[0] and relation.setdefault(a, b) == b
                        and inverse.setdefault(b, a) == a, key, "inconsistent symbol", a, b)
            matched.append((root, d))
    for (space, i), (_, j) in relation.items():
        require(identity(pcs, space, i) == identity(callers, space, j),
                "wrong declaration", space, i, j)
    # Reproduce the full, ordinary (unmarked) Lean input of the PCS checker.
    # This also tests the positions of the recorded symbols in its output.
    for root, d in matched:
        expected = raw(pcs, root)
        token = ullbc.symbol_map.set(lambda space, n: inverse[space, n][1])
        try:
            require(raw(callers, d) == expected, "projected body mismatch", path(d))
        finally:
            ullbc.symbol_map.reset(token)
    return relation
