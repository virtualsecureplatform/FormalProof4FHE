"""Trace the parent and child transcript locations in monomorphized ULLBC.

The solver only proposes local ownership tags. Lean checks the transfers,
ABI, callsite labels and active transcript throughout each accepted path.
"""
from collections import defaultdict
from dataclasses import dataclass, field

from .certify import certificate
from .project import local, path, reachable, require
from .effects import destination, methods
from .receivers import locals_used
from .routes import reachable as forward_mask


TRANSCRIPT = "helper::transcript::Transcript"
API = "helper::transcript::impl::"
FORK = API + "fork_classical_extension"
FINISH = API + "finish_classical_child"
OBSERVER = API + "is_classical"
ALTERNATIVE = API + "new_direct_extension"
FACTORIES = {API + name for name in (
    "new_classical", "new_classical_atomic_ntt", "new_classical_atomic_phases",
    "new_classical_atomic_zerocheck", "new_classical_atomic_columns",
)}
MUTATIONS = {API + name for name in (
    "append_message", "get_challenge", "get_vec_challenge", "get_challenge_bytes",
)}
MOVE_ADAPTERS = {"core::result::impl::" + op for op in ("branch", "map_err", "expect")} | {
    "core::option::impl::unwrap_or_else",
}


def fields(c, index):
    kind = c.types[index]["kind"]
    if isinstance(kind, dict):
        for variant in kind.get("Enum", []):
            yield from (item["ty"] for item in variant["fields"])
        yield from (item["ty"] for item in kind.get("Struct", []))


def carriers(c, ty, seen=()):
    """Count transcript paths, including closures, loans, tuples and
    monomorphized Option/Result fields. Require at most one per place.
    """
    t = c.resolve(ty)
    if "Ref" in t:
        return carriers(c, t["Ref"][1], seen)
    if "Adt" not in t:
        return 0
    adt = t["Adt"]
    tag = adt["id"]
    if isinstance(tag, dict) and "Adt" in tag:
        index = tag["Adt"]
        if index in seen:
            return 0
        if c.ty_name(ty) == TRANSCRIPT:
            return 1
        return sum(carriers(c, f, seen + (index,)) for f in fields(c, index))
    return sum(carriers(c, f, seen) for f in adt["generics"]["types"])


def zero_observer(c, body):
    """Check the read that produces the version test in both ZeroCheck helpers."""
    block, = body["body"]
    ops = [stmt["kind"] for stmt in block["statements"]]
    require(block["terminator"]["kind"] == "Return" and len(ops) == 3 and
            ops[0] == {"StorageLive": 0} and ops[2] == {"StorageDead": 1}, "ZeroCheck accessor")
    dst, read = ops[1]["Assign"]
    obj, field = read["Use"][0]["Copy"]["kind"]["Projection"]
    base, deref = obj["kind"]["Projection"]
    record, index = field["Field"]
    decl = c.types[record["Adt"][0]]
    require(local(dst) == 0 and local(base) == 1 and deref == "Deref" and
            path(decl) == TRANSCRIPT and decl["kind"]["Struct"][index]["name"] == "atomic_zerocheck",
            "ZeroCheck flag source")


def zero_test(c, fn):
    """Only the initial call to the flag accessor is specialized by the procedure table."""
    name = {"helper39": "sample_points", "helper54": "first_challenges"}.get(fn.key)
    if name is None:
        return
    first = fn.blocks[0]
    call = first["terminator"]["kind"]["Call"]["call"]
    assignments = [s["kind"]["Assign"] for s in first["statements"] if "Assign" in s["kind"]]
    (dst, rhs), = assignments
    receiver, = call["args"]
    base, deref = rhs["Ref"]["place"]["kind"]["Projection"]
    require(fn.full_name == "sumcheck::packed_zero::" + name and
            c.callee(call) == API + "uses_atomic_zerocheck" and
            local(receiver["Move"]) == local(dst) and rhs["Ref"]["kind"] == "Shared" and
            deref == "Deref" and local(base) == 1, fn.key, "ZeroCheck schedule receiver")


def hidden(c, table, call, allowed):
    """Follow the concrete helpers deliberately omitted from the call
    projection. A shared flag observation may only read. The packed
    callback shims may move or reborrow the tuple field, but may never
    write through a reference, escape it, or invoke any other routine.
    """
    index = destination(c, table, call)
    require(index is not None and 0 <= index < len(c.functions) and c.functions[index], "unresolved transcript adapter")
    fn = c.functions[index]
    require(path(fn) == allowed and "Unstructured" in fn["body"], "adapter body", allowed)
    body = fn["body"]["Unstructured"]
    slots = {v["index"] for v in body["locals"]["locals"] if carriers(c, v["ty"])}
    observer = allowed == API + "uses_atomic_zerocheck"
    if observer:
        zero_observer(c, body)
    require(0 not in slots and (slots == {1} if observer else 2 in slots),
            "unexpected transcript port", allowed)
    calls = []
    for block in body["body"]:
        for stmt in block["statements"]:
            operation = stmt["kind"]
            if isinstance(operation, dict) and "Assign" in operation:
                dst, rhs = operation["Assign"]
                require(local(dst) is not None, "indirect write", allowed)
                if set(locals_used(rhs)) & slots:
                    require("Use" in rhs or (not observer and local(dst) in slots and
                                              ("Aggregate" in rhs or "Ref" in rhs)),
                            allowed, "untracked access")
                    if local(dst) not in slots:
                        source = next(iter(rhs["Use"][0].values()))
                        require(not carriers(c, source["ty"]), "transcript cast", allowed)
            else:
                require(not set(locals_used(operation)) & slots, allowed, "adapter use")
        term = block["terminator"]["kind"]
        if "Call" in term:
            calls.append(term["Call"]["call"])
        else:
            require(not set(locals_used(term)) & slots, allowed, "adapter control flow")
    if allowed == "sumcheck::packed_zero::verify_with_rounds::impl::call_mut":
        require(len(calls) == 1, "packed callback forwarding")
        hidden(c, table, calls[0], "sumcheck::packed_zero::verify::impl::call_mut")
    else:
        require(not calls, "new transcript adapter call", allowed)


@dataclass
class Frame:
    key: str
    places: set
    params: list
    moves: list = field(default_factory=list)
    labels: dict = field(default_factory=lambda: defaultdict(list))
    destinations: dict = field(default_factory=dict)
    fixed: list = field(default_factory=list)

    def uses(self, expr):
        return [i for i in locals_used(expr) if i in self.places]

    def assign(self, c, bb, stmt):
        used = self.uses(stmt)
        if not used:
            return
        require("Assign" in stmt, self.key, bb, "unexpected transcript use", stmt)
        dst, rhs = stmt["Assign"]
        out = local(dst)
        if out in self.places and c.ty_name(dst['ty']) == 'core::option::Option':
            require('Use' in rhs or ('Aggregate' in rhs and rhs['Aggregate'][0]['Adt'][1] == 1),
                    self.key, bb, 'uninitialized optional transcript')
        if out not in self.places:
            # Inspecting an enum tag or moving a different field of a
            # capturing closure does not transfer its transcript.
            require(("Discriminant" in rhs or "Use" in rhs) and not carriers(c, dst["ty"]),
                    self.key, bb, "transcript escapes", rhs)
            return
        if len(used) == 1:
            # The result type contains a transcript only in its Ok case.
            require("Aggregate" in rhs and c.ty_name(dst["ty"]) == "core::result::Result" and
                    rhs["Aggregate"][0]["Adt"][1] == 1, self.key, bb, "missing source")
            return
        require(len(used) == 2 and used[0] == out and set(rhs) & {"Aggregate", "Use", "Ref"},
                self.key, bb, "ambiguous transcript transfer", rhs)
        self.moves.append((out, used[1]))

    def untracked(self, c, table, bb, call, args):
        name = c.callee(call)
        if name in MOVE_ADAPTERS:
            require(len(args) == 2 and [j for j, _ in args] == [0, 1],
                    self.key, bb, "changed transcript adapter", name)
            self.moves.append((args[0][1], args[1][1]))
            return
        if name == "core::ops::function::FnMut::call_mut":
            require(self.key in ("packedVisits", "zeroRounds") and
                    [j for j, _ in args] == [2], self.key, bb, "untracked callback")
            method = "verify_with_rounds" if self.key == "packedVisits" else "verify"
            hidden(c, table, call, f"sumcheck::packed_zero::{method}::impl::call_mut")
            return
        require(name == API + "uses_atomic_zerocheck" and
                [j for j, _ in args] == [1], self.key, bb, name, "untracked transcript API")
        hidden(c, table, call, name)
        self.fixed.append((args[0][1], False))

    def call(self, c, table, bb, call, sites):
        args = []
        dst = local(call["dest"])
        if dst in self.places:
            args.append((0, dst))
        for j, arg in enumerate(call["args"], 1):
            used = self.uses(arg)
            if used:
                require(len(used) == 1, self.key, bb, "multiple transcripts in one argument")
                args.append((j, used[0]))
        require(sorted(t for _, t in args) == sorted(self.uses(call)),
                self.key, bb, "unexpected place in call")
        if bb not in sites:
            if args:
                self.untracked(c, table, bb, call, args)
            return
        _, label, name, _ = sites[bb]
        require(self.destinations.setdefault(label, name) == name, self.key, bb, "merged target")
        self.labels[label].append(args)
        if name in FACTORIES | {ALTERNATIVE, FORK, FINISH}:
            fixed = ([(0, name == ALTERNATIVE)] if name not in (FORK, FINISH) else
                     [(0, True), (1, False)] if name == FORK else [(1, False), (2, True)])
            require([j for j, _ in fixed] == [j for j, _ in args], self.key, bb, name)
            self.fixed.extend((slot, owner) for (_, owner), (_, slot) in zip(fixed, args))

    @classmethod
    def extract(cls, c, table, fn, sites):
        zero_test(c, fn)
        slots = {v["index"]: carriers(c, v["ty"]) for v in fn.locals}
        require(all(k <= 1 for k in slots.values()), fn.key, "multiple transcript fields")
        places = {i for i, k in slots.items() if k}
        frame = cls(fn.key, places, sorted(i for i in places if i <= fn.arity))
        for bb in sorted(reachable(fn)):
            block = fn.blocks[bb]
            for statement in block["statements"]:
                frame.assign(c, bb, statement["kind"])
            term = block["terminator"]["kind"]
            if isinstance(term, dict) and "Call" in term:
                frame.call(c, table, bb, term["Call"]["call"], sites)
            elif frame.uses(term):
                # A bounds-check diagnostic in this Charon release can
                # name pre-inlining locals. Only the condition executes.
                require("Drop" in term or
                        ("Assert" in term and not frame.uses(term["Assert"]["assert"]["cond"])),
                        fn.key, bb, "unsupported access", term)
        return frame


def solve(c, modules):
    parts = [p for group in modules.values() for p in group]
    table = methods(c)
    frames = {fn.full_name: Frame.extract(c, table, fn, sites)
              for fn, _, _, sites, *_ in parts}
    tags, pairs = {}, []
    for name, f in frames.items():
        for j, owner in f.fixed:
            require(tags.setdefault((name, j), owner) == owner, name, j, "conflicting origin")
        pairs.extend(((name, j), (name, k)) for j, k in f.moves)
        for label, entries in f.labels.items():
            target = f.destinations[label]
            for args in entries:
                if target in frames:
                    require([j for j, _ in args] == frames[target].params, name, label,
                            "callee signature", target, args, frames[target].params)
                    pairs.extend(((name, t), (target, j)) for j, t in args)
                elif args:
                    require(target in MUTATIONS | FACTORIES | {FORK, FINISH, ALTERNATIVE, OBSERVER},
                            name, label, target, "unknown borrowing API")
    previous = -1
    while len(tags) > previous:
        previous = len(tags)
        for u, v in pairs:
            if v in tags:
                u, v = v, u
            if u in tags:
                require(tags.setdefault(v, tags[u]) == tags[u], u, v, "mixed parent and child")
    owners = {}
    for name, f in frames.items():
        require(all((name, k) in tags for k in f.places), name, "unresolved transcript")
        owners[f.key] = {k: tags[name, k] for k in sorted(f.places)}
    print("  Transcript loans:", len(tags), "places,", len(pairs), "transfers,", flush=True)
    return {f.key: f for f in frames.values()}, owners


def effect(frame, tags):
    if frame.key in ("beginDeferred", "multChild", "lookupChild"):
        return "openChild"
    if frame.key == "lookupFinish":
        return "closeChild"
    if tags:
        return "child" if all(tags.values()) else "main"
    if frame.key in ("wired", "v17") or frame.key.startswith(("call", "serve")):
        return "main"
    return "keep"


def refined(part):
    """Expose the mandatory fork and finish. Disallow repeated
    mutations on the other side of the fork or join.
    """
    fn, edges, plan, sites, names, _, guards = part
    if fn.key in ("lookupChild", "beginDeferred", "lookupFinish", "multChild"):
        required = {"lookupChild": [1, 2, 3, 7], "beginDeferred": [1, 2, 3, 7],
                    "lookupFinish": [1, 2, 5], "multChild": [1, 2, 3]}
        refined_plan = [([], [j]) for j in required[fn.key]]
    elif fn.key in ("algebra", "stackedAlgebra", "dispatch"):
        dispatch = fn.key == "dispatch"
        if dispatch:
            last = plan[-1][0]
            plan = plan[:-1] + [(last, [22]), (last, [23])]
        refined_plan = []
        child = False
        for loops, must in plan:
            remove = ({22} | (set() if child else set(range(25, 31))) if dispatch
                      else ({19} if child else set()))
            refined_plan.append(([j for j in loops if j not in remove], must))
            if (8 if dispatch else 4) in must:
                child = True
            if (22 if dispatch else 16) in must:
                child = False
    else:
        return None
    tests = sorted({j for _, j, name, _ in sites.values() if name == OBSERVER})
    blocked = {(i, j) for i, j, v, pos, tags in guards
               if v[0] == "ret" and v[1] in tests and (1 in tags) != pos}
    live = [e for e in edges if (e[0], e[2]) not in blocked]
    mask = forward_mask(live, set())
    mark = certificate([e for e in live if (mask >> e[0]) & 1], refined_plan, names)
    return refined_plan, tests, mask, mark


def emit_frame(frame, tags):
    present = sum(1 << i for i in tags)
    children = sum(1 << i for i, which in tags.items() if which)
    ports = [(j, tags[j]) for j in frame.params]
    access = sum(1 << j for j, occurrences in frame.labels.items()
                 if frame.destinations[j] in MUTATIONS and tags[occurrences[0][0][1]])
    lines = [
        f"def {frame.key}Ledger : Ledger :=",
        f"  ⟨⟨.{effect(frame, tags)},{str(ports).lower()}⟩,",
        f"   places 0x{present:x} 0x{children:x},",
        f"   {frame.moves},",
        "   (fun",
    ]
    for j, occurrences in sorted(frame.labels.items()):
        if any(occurrences):
            lines.append(f"    | {j} => {occurrences}")
    lines.extend(["    | _ => [[]]),", f"   Nat.testBit 0x{access:x}⟩", ""])
    return lines


def generate(data, parts, packed):
    frames, tags = data
    header = [
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustLoans",
        "",
        "@[expose] public section",
        "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
        "namespace FormalProof4FHE.HasteBoots.HayateRustSource.Transcripts",
        "open HayateRustFlow HayateRustCalls HayateRustRun",
        "open HayateRustLoans HayateRustClassical HayateRustAtFrame",
        "set_option maxRecDepth 54000",
        "set_option maxHeartbeats 20000000",
        "set_option exponentiation.threshold 1024",
        "",
        "def places (mask children slot : Nat) : Option Bool :=",
        "  if mask.testBit slot then some (children.testBit slot) else none",
        "",
    ]
    for f, *_ in parts:
        header.extend(emit_frame(frames[f.key], tags[f.key]))
    header.append("def book : Book")
    for i, (f, *_) in enumerate(parts):
        header.append(f"  | {i} => {f.key}Ledger")
    header.extend(["  | _ => v16Ledger", ""])
    special = {}
    for i, part in enumerate(parts):
        proof = refined(part)
        if not proof:
            continue
        stages, js, mask, mark = proof
        key = part[0].key
        special[i] = key
        values = ", ".join(f"⟨{loop},{must}⟩" for loop, must in stages)
        header.extend([
            f"def {key}Plan : Plan := [{values}]",
            f"private def {key}Proof : Table := unpack 0x{packed(mark):x}",
            f"theorem {key}Trace {{α S : Type}} {{model : Model α}} {{a : Call α}}",
            "    {invoke : HayateRustOperands.Invoke α S} {x y : S} {es : List (Line α S)}",
            f"    (h : Facts model invoke {i} a x y es)",
            f"    (read : ClassicalReads (library {i}) es) : Follows {key}Plan es :=",
            f"  accepted (mark := {key}Proof) (g := HayateRustRequire.prune",
            f"    (narrow (library {i}).code (library {i}).guards (mode {js})) 0x{mask:x})",
            "    (by decide +kernel)",
            "    (HayateRustRequire.trim (by decide +kernel)",
            f"      (restricted (js := {js}) h (by decide +kernel) read))",
            "",
        ])
    header.append("def sequence : Nat → Plan")
    for i, key in special.items():
        header.append(f"  | {i} => {key}Plan")
    header.extend([
        "  | i => (library i).plan", "",
        "theorem order {α S : Type} {model : Model α} {a : Call α}",
        "    {invoke : HayateRustOperands.Invoke α S} {x y : S} {es : List (Line α S)}",
        "    {i : Nat} (h : Facts model invoke i a x y es)",
        "    (read : ClassicalReads (library i) es) : Follows (sequence i) es := by",
    ])
    for i, key in special.items():
        header.append(f"  by_cases h{i} : i = {i}")
        header.append(f"  · subst i; exact {key}Trace h read")
    header.extend([
        "  simpa only [sequence," + ",".join("h" + str(i) for i in special) + "] using h.order",
        "",
    ])
    for i in range(len(parts)):
        header.append(f"private theorem frame{i} : sound book {i} (sequence {i}) = true := by decide +kernel")
    header.extend(["", "theorem certified (i : Nat) : sound book i (sequence i) = true :=",
                   "  match i with"])
    for i in range(len(parts)):
        header.append(f"  | {i} => frame{i}")
    header.extend([
        f"  | n+{len(parts)} => by",
        f"    have e : book (n+{len(parts)}) = book 0 := rfl",
        f"    have fn : library (n+{len(parts)}) = library 0 := rfl",
        f"    have seq : sequence (n+{len(parts)}) = sequence 0 := rfl",
        "    rw [equivalent e fn,seq]",
        "    exact frame0",
        "",
        "theorem active {α S : Type} {model : Model α} {a : Call α}",
        "    {invoke : HayateRustOperands.Invoke α S} {x y : S} {es : List (Line α S)}",
        "    {i : Nat} {start finish : Bool} (h : Facts model invoke i a x y es)",
        "    (read : ClassicalReads (library i) es)",
        "    (ok : (book i).summary.effect.step start = some finish) :",
        "    Session book i start es finish :=",
        "  tracked (certified i) (order h read) ok",
        "",
        "end FormalProof4FHE.HasteBoots.HayateRustSource.Transcripts",
        "",
    ])
    return "\n".join(header)
