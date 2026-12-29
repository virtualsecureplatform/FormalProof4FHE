"""Recover frame-local SHAKE receivers and exclude aliases in normal MIR."""
from collections import Counter, defaultdict

from .project import local, normal, reachable, require


NEW = "pcs::utils::hash::Hash::new"
UPDATE = "pcs::utils::hash::impl::update_hash_value"
RESET = "pcs::utils::hash::impl::output_reset"


def locals_used(expr):
    if isinstance(expr, dict):
        if "Local" in expr:
            yield expr["Local"]
        for value in expr.values():
            yield from locals_used(value)
    if isinstance(expr, list):
        for x in expr:
            yield from locals_used(x)


def receivers(fn, sites):
    """The owner is a stack local assigned at new. Each two-phase loan
    has one producer and one consumer. Check all uses of both places,
    including nested projections, raw addresses and call destinations.
    """
    selected = {i: (letter, path) for i, (_, letter, path, _) in sites.items()
                if path in (NEW, UPDATE, RESET)}
    if not selected:
        return []
    uses, allowed = Counter(), Counter()
    refs = defaultdict(list)
    for i in reachable(fn):
        block = fn.blocks[i]
        for statement in block["statements"]:
            action = statement["kind"]
            uses.update(locals_used(action))
            if pair := action.get("Assign"):
                dest, rhs = pair
                ref = rhs.get("Ref")
                if ref and ref["kind"] in ("TwoPhaseMut", "Mut"):
                    refs[local(dest)].append(local(ref["place"]))
        term = block["terminator"]["kind"]
        uses.update(locals_used(term))
        if isinstance(term, dict) and (drop := term.get("Drop")):
            allowed[local(drop["place"])] += 1

    rows = []
    owners, loans = set(), set()
    for i, (letter, name) in sorted(selected.items(), key=lambda pair: pair[1][0]):
        call = fn.blocks[i]["terminator"]["kind"]["Call"]["call"]
        if name == NEW:
            place = local(call["dest"])
            require(place is not None and place > fn.arity and not call["args"],
                    fn.key, i, "hash constructor destination")
            require(place not in owners, fn.key, i, "multiple constructors")
            owners.add(place)
            allowed[place] += 1
            rows.append((letter, place, 0))
        else:
            args = call["args"]
            require(len(args) == (2 if name == UPDATE else 1) and "Move" in args[0],
                    fn.key, i, "hash receiver convention")
            temp = local(args[0]["Move"])
            require(temp is not None and temp > fn.arity and len(refs[temp]) == 1
                    and temp not in loans, fn.key, i, "ambiguous loan")
            place, = refs[temp]
            loans.add(temp)
            allowed[temp] += 2
            allowed[place] += 1
            rows.append((letter, place, temp))
    require(len(owners) == 1 and owners.isdisjoint(loans)
            and all(place in owners for _, place, _ in rows),
            fn.key, "hash engine does not belong to the frame")
    for k in owners | loans:
        require(uses[k] == allowed[k], fn.key, "untracked local use", k, uses[k], allowed[k])
    require(len({row[0] for row in rows}) == len(rows), fn.key, "ambiguous call site")
    return rows


def direct(fn, i):
    """Track a call result if its destination is the unchanged return place."""
    term = fn.blocks[i]["terminator"]["kind"]
    if local(term["Call"]["call"]["dest"]) != 0:
        return False
    stack, seen = list(normal(term)), set()
    while stack:
        j = stack.pop()
        if j in seen:
            continue
        seen.add(j)
        block = fn.blocks[j]
        next_op = block["terminator"]["kind"]
        suffix = [action["kind"] for action in block["statements"]] + [next_op]
        require(0 not in locals_used(suffix), fn.key, j, "use of return place after digest result")
        require(not any(action in ({"StorageLive": 0}, {"StorageDead": 0})
                        for action in suffix), fn.key, j, "return place lifetime")
        stack.extend(normal(next_op))
    return True


def digest_results(parts):
    """A digest returned by a nested method can flow straight into _0.

    Compare the interned release type with the result of the actual SHAKE
    reset and check that all continuations leave the destination intact.
    """
    names = {fn.full_name for fn, *_ in parts}
    resets = [fn.blocks[p]["terminator"]["kind"]["Call"]["call"]["dest"]["ty"]
              for fn, _, _, sites, *_ in parts
              for p, (_, _, name, _) in sites.items() if name == RESET]
    require(resets and all(ty == resets[0] for ty in resets), "inconsistent SHAKE result types")
    rows = set()
    for i, (fn, _, _, sites, *_) in enumerate(parts):
        for p, (_, letter, name, _) in sites.items():
            op = fn.blocks[p]["terminator"]["kind"]
            if name not in names or not isinstance(op, dict) or "Call" not in op:
                continue
            dest = op["Call"]["call"]["dest"]
            if dest["ty"] != resets[0] or not direct(fn, p):
                continue
            require(sum(1 for _, slot, _, _ in sites.values() if slot == letter) == 1,
                    fn.key, letter, "ambiguous return site")
            rows.add((i, letter))
    return [f"  | {i}, {letter} => true" for i, letter in sorted(rows)]


def generate(parts):
    ns = "FormalProof4FHE.HasteBoots.HayateRustSource"
    lines = ["module", "public import " + ns + ".Library", "", "@[expose] public section",
             "-- Generated from mutable places by scripts/check-hayate-source.py.",
             "namespace " + ns, "open HayateRustCalls", "",
             "/-- Constructor destination or borrowed local, and the borrow temporary.",
             "    The constructor has no temporary. -/",
             "def hashPlace : Nat → Nat → Option (Nat × Nat)"]
    outputs = []
    count = 0
    for i, (fn, _, _, sites, *_) in enumerate(parts):
        rows = receivers(fn, sites)
        if rows:
            lines.append("  -- " + fn.full_name)
            for letter, owner, temp in rows:
                count += 1
                lines.append(f"  | {i}, {letter} => some ({owner}, {temp})")
            for point, (_, letter, path, _) in sites.items():
                if path == RESET and direct(fn, point):
                    outputs.append(f"  | {i}, {letter} => true")
    require(count, "no hash receivers")
    lines.extend(["  | _, _ => none", "",
                  "/-- The SHAKE return is written directly to the return place. -/",
                  "def returnsReset : Nat → Nat → Bool", *outputs,
                  "  | _, _ => false", "",
                  "/-- A nested method writes the unchanged digest to the return place. -/",
                  "def forwardsDigest : Nat → Nat → Bool", *digest_results(parts),
                  "  | _, _ => false", "", "end " + ns, ""])
    return "\n".join(lines)
