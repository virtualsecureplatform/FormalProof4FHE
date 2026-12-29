"""Suggest live raw tags for the independent Lean control-flow check.

Switches, unwraps and checked returns can observe a tag before a write.
The word pass adds expression operands and compiler assertion results.
A copy matters when its destination is live, and data-cell views obtain
the tag from the bank. Lean checks the hints against every instruction
and every normal outgoing edge, including loop back edges.
"""
from . import mir
from .project import normal, reachable, root, variable


def instructions(q, i, refs, checked):
    """Yield (write, source), using a missing write for an actual test."""
    block = q.f.blocks[i]
    for st in block["statements"]:
        raw = mir.statement(q.c, st, None)
        if raw:
            op, dest, *args = raw.split()
            src = int(args[0]) if op in {".use", ".discriminant"} else None
            yield int(dest), src
    t = q.end(i)
    if t == "Return" and checked:
        yield None, 0
    elif "Switch" in t:
        yield None, variable(t["Switch"]["discr"])
    elif "Call" in t:
        call = t["Call"]["call"]
        op, *args = mir.callee(q.c, q.f, call, i, q.sel, refs).strip("()").split()
        if op == ".unwrap":
            yield None, int(args[0])
        yield root(call["dest"]), int(args[0]) if op in {".branch", ".map"} else None


def hints(q, views, checked, *, writes=None, tests=()):
    refs = mir.site_forms(q.sel, q.args)
    passed = {t.number: t.slot for t in tests}

    def steps(i):
        reads = {row.ordinal: row.reads() for row in (writes or {}).get(i, ())}
        for k, instruction in enumerate(instructions(q, i, refs, checked)):
            for src in reads.get(k, ()):
                yield None, src
            yield instruction
        if i in passed:
            yield None, passed[i]

    blocks = {i: (list(steps(i)), normal(q.end(i)))
              for i in reachable(q.f)}
    live = {i: set() for i in blocks}
    changed = True
    while changed:
        changed = False
        for i in reversed(blocks):
            steps, successors = blocks[i]
            need = set().union(*(live[t] for t in successors))
            for dst, src in reversed(steps):
                observe = dst is None or dst in need
                need.discard(dst)
                if observe and src is not None and src not in views:
                    need.add(src)
            if not need <= live[i]:
                live[i].update(need)
                changed = True
    # Program counter zero is the normal exit. Rust block n has counter n+1.
    end = max((i for i, tags in live.items() if tags), default=-1)
    return [[]] + [sorted(live.get(i, ())) for i in range(end+1)]


def generate(tables, parts, *, word_inputs=None):
    name = "liveTags" if word_inputs is None else "liveWords"
    checker = "HayateRustTagReads" if word_inputs is None else "HayateRustWordFlow"
    lines = [
        "module", "",
        "@[expose] public section",
        f"-- Generated control-flow hints checked by {checker}.",
        "namespace " + mir.NS, "",
    ]
    for f, *_ in parts:
        rows = ["[" + ",".join(map(str, tags)) + "]" for tags in tables[f.key]]
        # A two-level lookup bounds the list traversal for large methods.
        chunks = ["[" + ",".join(rows[i:i+16]) + "]" for i in range(0, len(rows), 16)]
        lines.append(f"def {f.key}.{name} : List (List (List Nat)) :=")
        lines.append("  [" + ",\n   ".join(chunks) + "]")
    lines.extend(["", f"def {name} : Nat → List (List (List Nat))"])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => {f.key}.{name}")
    if word_inputs is not None:
        lines.extend(["  | _ => []", "", "def wordInputs : Nat → List Nat"])
        for i, (f, *_) in enumerate(parts):
            if word_inputs[f.key]:
                lines.append(f"  | {i} => {word_inputs[f.key]}")
    lines.extend(["  | _ => []", "", "end " + mir.NS, ""])
    return "\n".join(lines)
