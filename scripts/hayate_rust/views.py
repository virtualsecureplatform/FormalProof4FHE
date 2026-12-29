"""Suggest data-cell views of observed discriminants and Booleans.

A control copy propagates the requested view to its source. The Lean
checker validates these choices at every projected write to the slot.
"""
from .mir import statement
from .project import local, require


def labels(q, observed):
    seeds = {".boolean": ".truth", ".tag": ".disc", ".copyPresence": ".presence"}
    result = {}
    todo = [(d, seeds[v]) for d, v in observed.items() if v in seeds]
    while todo:
        d, kind = todo.pop()
        if d in result:
            require(result[d] == kind, q.f.key, d, result[d], kind)
            continue
        result[d] = kind
        for pc, op, _ in q.writes[d]:
            if op != "assign":
                continue
            for st in q.f.blocks[pc]["statements"]:
                code = st["kind"]
                if "Assign" in code and local(code["Assign"][0]) == d:
                    tag = statement(q.c, st, None).split()
                    if tag[0] in {".discriminant", ".use"}:
                        todo.append((int(tag[2]), kind))
    return result


def section(f, record):
    lines = ["namespace " + f.key, "def tags : HayateRustRegisterView.Views"]
    for d, rule in sorted(record.items()):
        lines.append(f"  | {d} => {rule}")
    lines.extend([
        "  | _ => .separate", "",
        "theorem compatible_tags :",
        "    HayateRustRegisterView.valid tags registers producers blocks = true :=",
        "  by decide +kernel", "",
        "end " + f.key, "",
    ])
    return "\n".join(lines)

NS = "FormalProof4FHE.HasteBoots.HayateRustSource"


def module(imports, sections):
    return "\n".join([
        "module",
        *("public import " + NS + "." + imp for imp in imports),
        "public import FormalProof4FHE.HasteBoots.HayateRustRegisterView",
        "", "@[expose] public section",
        "-- Generated from normal control flow by scripts/check-hayate-source.py.",
        "namespace " + NS,
        "",
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 65000000", "",
        *sections, "", "end " + NS, "",
    ])


def generate(modules, parts):
    files = {}
    for name, group in modules.items():
        label = name.capitalize()
        files["Views" + label] = module(["Switches" + label],
            [section(f, modules.switches[f.key][3]) for f, *_ in group])
    lines = ["def tags : Nat → HayateRustRegisterView.Views"]
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => {f.key}.tags")
    lines.extend([
        "  | _ => v16.tags", "",
        "theorem views_valid (i : Nat) :",
        "    HayateRustRegisterView.valid (tags i) (registers i) (producers i) (methods i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.compatible_tags")
    lines.append(f"  | _+{len(parts)} => exact v16.compatible_tags")
    files["Views"] = module(["Switches", *files], lines)
    files["Operators"] = operators(parts)
    files["Booleans"] = booleans(parts)
    return files


def operators(parts):
    lines = [
        "module",
        "public import " + NS + ".Blocks",
        "public import FormalProof4FHE.HasteBoots.HayateRustComparators",
        "", "@[expose] public section",
        "-- Generated from normal call sites by scripts/check-hayate-source.py.",
        "namespace " + NS,
        "set_option maxRecDepth 60000",
        "set_option maxHeartbeats 24000000", "",
    ]
    for f, *_ in parts:
        lines.append(f"theorem {f.key}.comparisons : HayateRustComparators.valid {f.key}.blocks = true :=")
        lines.append("  by decide +kernel")
    lines.extend([
        "", "theorem comparisons_valid (i : Nat) : HayateRustComparators.valid (methods i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.comparisons")
    lines.append(f"  | _+{len(parts)} => exact v16.comparisons")
    lines.extend(["", "end " + NS, ""])
    return "\n".join(lines)


def booleans(parts):
    lines = [
        "module",
        "public import " + NS + ".Switches",
        "public import FormalProof4FHE.HasteBoots.HayateRustBoolean",
        "", "@[expose] public section",
        "-- Generated from normal call sites by scripts/check-hayate-source.py.",
        "namespace " + NS,
        "set_option maxRecDepth 62000",
        "set_option maxHeartbeats 32000000", "",
    ]
    for f, *_ in parts:
        lines.append(f"theorem {f.key}.polarity :")
        lines.append(f"    HayateRustBoolean.validCalls {f.key}.blocks {f.key}.producers = true :=")
        lines.append("  by decide +kernel")
    lines.extend([
        "", "theorem polarity_valid (i : Nat) :",
        "    HayateRustBoolean.validCalls (methods i) (producers i) = true := by",
        "  match i with",
    ])
    for i, (f, *_) in enumerate(parts):
        lines.append(f"  | {i} => exact {f.key}.polarity")
    lines.append(f"  | _+{len(parts)} => exact v16.polarity")
    lines.extend(["", "end " + NS, ""])
    return "\n".join(lines)
