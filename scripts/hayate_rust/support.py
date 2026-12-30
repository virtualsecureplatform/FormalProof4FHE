"""Collect direct and higher-order edges behind local verifier operations.

Use the concrete definition IDs until the work list is empty. Merge paths
with the same printed name only by taking the union of their outgoing
edges. This last step may add paths but cannot hide a reachable symbol.
"""
from collections import defaultdict
import json

from . import dispatch, effects
from .project import path, reachable, require

# Monitored sites with separate transcript, hash or worker semantics.
SPECIAL = (effects.HASH_OPS | {effects.ALT_DIGEST, effects.PARALLEL} |
           {effects.TRANSCRIPT + n for n in effects.MESSAGES | {"is_classical"}})
# No other method in these namespaces may be reached as an erased computation.
PASSIVE = {
    effects.TRANSCRIPT + n for n in ("new", "new_direct", "uses_atomic_zerocheck")
} | {effects.HASH + "impl::" + n for n in ("as_ref", "eq", "clone")}


def is_cleanup(name):
    return name.endswith("::impl::drop_glue") or name == "core::ptr::drop_glue"


def closure_targets(c, impls, item):
    """Follow every implemented call mode, including forwarding shims."""
    info = item["src"]["Closure"]["info"]
    modes = [("fn_once_impl", "call_once", None),
             ("fn_mut_impl", "call_mut", "Mut"), ("fn_impl", "call", "Shared")]
    count = {"FnOnce": 1, "FnMut": 2, "Fn": 3}[info["kind"]]
    signature = info["signature"]["skip_binder"]
    for pos, (key, method, mode) in enumerate(modes):
        entry = info[key]
        require((entry is not None) == (pos < count), path(item), "closure call mode", key)
        if entry is None:
            continue
        impl = entry["skip_binder"]["id"]
        hits = impls.get((impl, 0), ())
        require(len(hits) == 1, path(item), method, "unresolved closure", impl)
        d = c.functions[hits[0]]
        fn = d["signature"]
        require(path(d).endswith("::" + method) and not fn["is_unsafe"] and
                not fn["is_variadic"] and fn["abi"] == "Rust", path(item), method)
        receiver, args = fn["inputs"]
        if mode is not None:
            _, receiver, how = c.resolve(receiver)["Ref"]
            require(how == mode, path(item), method, "closure borrow")
        require(c.resolve(receiver)["Adt"]["id"] == {"Adt": item["def_id"]},
                path(item), method, "closure receiver")
        pair = c.resolve(args)["Adt"]
        require(pair["id"] == "Tuple", path(item), method, "closure argument tuple")
        dispatch.check_signature(c, (path(item), method), signature,
                                 pair["generics"]["types"], fn["output"])
        yield hits[0]


def callbacks(c, impls, call):
    """Check argument types, concrete generic parameters and captured fields."""
    found, seen = set(), set()

    def walk(ty):
        t = c.resolve(ty)
        require(len(t) == 1, "call argument type", t)
        kind, value = next(iter(t.items()))
        if kind == "Literal":
            return
        if kind == "Ref":
            return walk(value[1])
        if kind in ("Array", "Slice"):
            return walk(value[0] if kind == "Array" else value)
        if kind == "FnDef":
            fn = value["skip_binder"]
            j = fn["kind"]["Fun"]["Regular"]
            require(not c.functions[j]["signature"]["is_unsafe"], path(c.functions[j]),
                    "unsafe function argument")
            found.add(j)
            for child in fn["generics"]["types"]:
                walk(child)
            return
        require(kind == "Adt", "unresolved callback type", kind)
        for child in value["generics"]["types"]:
            walk(child)
        i = value["id"]
        if i == "Tuple" or i == {"Builtin": "Str"}:
            return
        index = i["Adt"]
        if index in seen:
            return
        seen.add(index)
        d = c.types[index]
        require(d["def_id"] == index, "argument type index")
        if "Closure" in d["src"]:
            found.update(closure_targets(c, impls, d))
        last = d["item_meta"]["name"][-1]
        if "Instantiated" in last:
            for child in last["Instantiated"]["skip_binder"]["types"]:
                walk(child)
        # The transcript is a receiver with separate sampling semantics.
        # Its stored function pointers are not closure arguments. An actual
        # indirect call or argument of pointer type still has to resolve.
        if path(d) == "helper::transcript::Transcript":
            return
        variants = d["kind"]
        if variants == "Opaque":
            return
        if "Struct" in variants:
            fields = variants["Struct"]
        else:
            fields = [f for v in variants["Enum"] for f in v["fields"]]
        for field in fields:
            walk(field["ty"])

    for op in call["args"]:
        walk(next(iter(op.values()))["ty"])
    return found


def inventory(c, modules, instances, calls):
    impls = effects.methods(c)
    todo, seen, sites = [], set(), {}
    rows = defaultdict(set)
    names = defaultdict(set)
    leaves = set()

    def symbol(j):
        return dispatch.ENCODER if j is None else path(c.functions[j])

    def edges(decl, b, j):
        op = decl["body"]["Unstructured"]["body"][b]["terminator"]["kind"]["Call"]["call"]
        extra = callbacks(c, impls, op)
        todo.append(j)
        todo.extend(extra)
        return symbol(j), sorted({symbol(k) for k in extra})

    def clean(decl, b):
        j = dispatch.cleanup(c, decl, b)
        todo.append(j)
        return symbol(j)

    for group in modules.values():
        for f, _, _, selected, *_ in group:
            entries = {}
            for b, j in calls[f.key].items():
                if b in selected:
                    if b not in modules.external[f.key] or symbol(j) in SPECIAL:
                        continue
                entries[b] = edges(instances[f.key], b, j)
            for b in reachable(f):
                if "Drop" in f.blocks[b]["terminator"]["kind"]:
                    require(b not in entries, f.key, b, "overlapping drop")
                    entries[b] = clean(instances[f.key], b), []
            sites[f.key] = entries
    while todo:
        j = todo.pop()
        if j in seen:
            continue
        seen.add(j)
        s = symbol(j)
        names[s].add(j)
        require(s != effects.ALT_DIGEST and (s in PASSIVE or is_cleanup(s) or
                not s.startswith((effects.HASH, effects.TRANSCRIPT))),
                "unaccounted verifier effect", s)
        if j is None or c.functions[j]["body"] == "Opaque":
            leaves.add(s)
            continue
        d = c.functions[j]
        require("Unstructured" in d["body"], "missing helper body", s)
        out = rows[s]  # Keep functions with no calls distinct from imports.
        for b, block in enumerate(d["body"]["Unstructured"]["body"]):
            term = block["terminator"]["kind"]
            if "Call" in term:
                target, extra = edges(d, b, dispatch.resolve(c, impls, d, b))
                out.add(target)
                out.update(extra)
            if "Drop" in term:
                out.add(clean(d, b))
        require(not is_cleanup(s) or all(is_cleanup(n) for n in out),
                "non-cleanup call in destructor", s)
    require(not (set(rows) & leaves), "ambiguous import", set(rows) & leaves)
    nodes = {s: (len(ids), None if s in leaves else sorted(rows[s]))
             for s, ids in sorted(names.items())}
    return nodes, sites


def generate(data, parts):
    nodes, sites = data
    # Put the frequent Result tag tests first for kernel evaluation.
    ordered = sorted(nodes, key=lambda s: (is_cleanup(s), not s.startswith(dispatch.RESULT), s))
    numbers = {s: i for i, s in enumerate(ordered)}

    def indices(names):
        return "[" + ",".join(str(numbers[s]) for s in names) + "]"

    out = [
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks",
        "", "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace FormalProof4FHE.HasteBoots.HayateRustSource.Support", "",
        "/-- Outgoing calls include the union of all concrete instances.",
        "    A missing list denotes a library boundary, an empty one a leaf body. -/",
        "structure Node where",
        "  symbol : String",
        "  instances : Nat",
        "  children : Option (List Nat)", "",
        "structure Route where",
        "  number : Nat",
        "  target : Nat",
        "  callbacks : List Nat", "",
        "set_option maxRecDepth 18000", "set_option maxHeartbeats 8000000", "",
    ]
    chunks = []
    for start in range(0, len(ordered), 32):
        name = "section" + str(len(chunks))
        chunks.append(name)
        rows = []
        for s in ordered[start:start + 32]:
            n, children = nodes[s]
            links = "none" if children is None else "some " + indices(children)
            rows.append(f"⟨{json.dumps(s)},{n},{links}⟩")
        out += [f"def {name} : List Node :=", "  [" + ",\n   ".join(rows) + "]", ""]
    out += ["def graph : List Node :=", "  [" + ",".join(chunks) + "].flatten", ""]
    split = sum(not is_cleanup(s) for s in ordered)
    suffix = "::drop_glue"
    require(all(s.endswith(suffix) for s in ordered[split:]), "cleanup name")
    stems = [json.dumps(s[:-len(suffix)]) for s in ordered[split:]]
    out += [f"def cleanupStart : Nat := {split}", "",
            "def cleanupBases : List String :=", "  [" + ",\n   ".join(stems) + "]", ""]
    cases = []
    for i, (f, *_) in enumerate(parts):
        entries = sites[f.key]
        if not entries:
            continue
        rows = [f"⟨{b},{numbers[s]},{indices(extra)}⟩" for b, (s, extra) in sorted(entries.items())]
        cases.append(f"  | {i} => roots{i}")
        out += [f"def roots{i} : List Route := -- {f.key}", "  [" + ",\n   ".join(rows) + "]", ""]
    out += ["def roots : Nat → List Route", *cases, "  | _ => []", "",
            "end FormalProof4FHE.HasteBoots.HayateRustSource.Support", ""]
    return "\n".join(out)
