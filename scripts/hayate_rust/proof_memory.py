"""Generate lossless Rust datum writers for the monomorphized proof fields."""

from .project import path, require
from .proofs import ROOTS, WHIR, Proofs, args, constant


def _record(name, idx, fields):
    """Prove injectivity by splitting the actual list of stored fields."""
    slots = [f"f{i}" for i in range(len(fields))]
    lines = [f"def {name}.memory (w : Fields e) : Writer ({name}.encode e) :="]
    for slot, (_, writer) in zip(slots, fields):
        lines.append(f"  let {slot} := {writer}")
    lines += [f"  {{ put := record {idx} [", "      " + ",\n      ".join(
        slot + ".put" for slot in slots) + "]",
        "    unique := by", "      intro x y h"]

    def values(side):
        terms = [f"{slot}.value {side}.{field}" for slot, (field, _) in zip(slots, fields)]
        return "[\n          " + ",\n          ".join(terms) + "]"

    lines += [f"      have eq : Datum.data {idx} none {values('x')} =",
              f"          Datum.data {idx} none {values('y')} := h",
              "      cases x; cases y",
              "      simpa only [Datum.data.injEq,List.cons.injEq,Writer.same,true_and,and_true,",
              f"        {name}.mk.injEq] using eq }}", ""]
    return lines


def _enum(name, idx, variants):
    lines = [f"def {name}.memory (w : Fields e) : Writer ({name}.encode e) :="]
    for i, (_, writer) in enumerate(variants):
        lines.append(f"  let f{i} := {writer}")
    lines.append("  { put := fun")
    for i in range(len(variants)):
        lines.append(f"      | .variant {i} [v] => .data {idx} (some {i}) [f{i}.put v]")
    lines += ["      | _ => .vacant", "    unique := by",
              "      intro x y h",
              "      cases x <;> cases y <;> try solve | cases (Datum.data.inj h).2.1"]
    for i, (tag, _) in enumerate(variants):
        lines.append(f"      · exact congrArg {name}.{tag} (f{i}.unique _ _ "
                     "(List.cons.inj (Datum.data.inj h).2.2).1)")
    lines[-1] += " }"
    return lines + [""]

class Writers:
    def __init__(self, crate, proofs, schema=WHIR):
        self.schema = schema
        self.c = crate
        self.proofs = proofs
        self.seen = {}
        self.rows = []

    def kind(self, ty):
        t = self.c.resolve(ty)
        if "Literal" in t:
            return {"U32": "w.uint32", "U64": "w.uint64"}[t["Literal"]["UInt"]]
        if "Array" in t:
            element, size = t["Array"]
            require(constant(size) == 2, "proof array size", size)
            return f"w.array2 ({self.kind(element)})"
        adt = t["Adt"]
        if adt["id"] == "Tuple":
            pair = adt["generics"]["types"]
            if not pair:
                return "empty"
            require([self.kind(x) for x in pair] == ["w.vec (w.gold)", "w.gold"],
                    "expected proof ciphertext pair")
            return "w.ciphertext"
        idx = adt["id"]["Adt"]
        if idx not in self.seen:
            self.seen[idx] = self.record(idx)
        return self.seen[idx]

    def record(self, idx):
        d = self.c.types[idx]
        title, kind = path(d), d["kind"]
        require(d["def_id"] == idx, "misindexed proof declaration", idx)
        # These three primitive IDs are also used by the Aeneas writers.
        if title == "algebra::goldilocks::Goldilocks":
            require(idx == self.schema.gold, "Goldilocks declaration", idx)
            return "w.gold"
        if title == "algebra::extension::binomial_extension::BinomialExtensionField":
            require(idx == self.schema.extension, "sextic declaration", idx)
            return "w.extension"
        if title == "pcs::utils::hash::Digest512":
            require(idx == self.schema.digest, "Digest512 declaration", idx)
            return "w.digest"
        if title == "alloc::vec::Vec":
            item, _ = args(d)["types"]
            return f"w.vec ({self.kind(item)})"
        if title == "core::marker::PhantomData":
            require(kind == {"Struct": []}, "proof marker", kind)
            return f"phantom {idx}"
        if title == "core::option::Option":
            [payload] = kind["Enum"][1]["fields"]
            return f"option {idx} ({self.kind(payload['ty'])})"
        name = self.proofs.seen[idx][0].removesuffix(" c")
        require(name in self.proofs.names, "unknown proof declaration", title)
        if "Struct" in kind:
            fields = [(f["name"], self.kind(f["ty"])) for f in kind["Struct"]]
            if name in ROOTS.values() and name != "WiredPrefixVirtualGkrProof":
                require(fields[0] == ("profile_id", "w.digest"), "proof profile", fields)
                fields[0] = ("profile_id", "inner w.digest")
            self.rows.extend(_record(name, idx, fields))
        else:
            variants = []
            for branch in kind["Enum"]:
                [field] = branch["fields"]
                variants.append((branch["name"], self.kind(field["ty"])))
            self.rows.extend(_enum(name, idx, variants))
        return f"{name}.memory w"

def generate(c, functions, schema=WHIR):
    proofs = Proofs(c)
    writers = Writers(c, proofs, schema)
    for (key, name), idx in zip(ROOTS.items(), schema.roots, strict=True):
        arg = functions[key]["signature"]["inputs"][3]
        _, ty, mut = c.resolve(arg)["Ref"]
        require(mut == "Shared" and c.resolve(ty)["Adt"]["id"] == {"Adt": idx},
                "verifier proof reference", key, idx)
        require(proofs.kind(ty)[0] == name + " c" and writers.kind(ty) == name + ".memory w",
                "proof writer", key, name)
    require(writers.seen.keys() == proofs.seen.keys(), "unwritten proof types")
    return "\n".join([
        "module",
        "public import FormalProof4FHE.HasteBoots." + schema.module,
        "public import FormalProof4FHE.HasteBoots.HayateRustUllbcWriter",
        "",
        "@[expose] public section",
        f"-- Generated by scripts/{schema.generator} from the Rust proof declarations.",
        "namespace " + schema.namespace,
        "open HayateRustRepresentation HayateRustUllbcWriter",
        "open HayateRustUllbcHeap (Datum)",
        "noncomputable section",
        "set_option maxRecDepth 24000",
        "set_option maxHeartbeats 6000000",
        "variable {α : Type} {c : Carrier} {e : Encoding α c}",
        "",
        *writers.rows,
        "end",
        "end " + schema.namespace,
        "",
    ])
