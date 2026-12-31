"""Recover the concrete typed proof arguments from monomorphized Rust declarations.

Fields are numbered in Rust declaration order. Rust memory layout, ownership,
and byte deserialization are deliberately outside this extensional projection.
"""
from dataclasses import dataclass

from .project import path, require

ROOTS = {
    "callDirect": "VirtualGkrProof",
    "callBatch": "BatchedVirtualGkrProof",
    "callPrefix": "PrefixVirtualGkrProof",
    "callWired": "WiredPrefixVirtualGkrProof",
}
NAMESPACE = "FormalProof4FHE.HasteBoots.HayateRustSource.Proofs"


@dataclass(frozen=True)
class Schema:
    """Declaration numbers are local to the monomorphized extraction."""
    namespace: str
    module: str
    generator: str
    gold: int
    extension: int
    digest: int
    roots: tuple[int, int, int, int]


WHIR = Schema(NAMESPACE, "HayateRustSource.Proofs", "check-hayate-source.py",
              2, 3, 5, (7, 14, 15, 17))
PROJECTED = Schema("FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller.Records",
                   "HayateJointSurfaceRecords", "check-hayate-joint-surface.py",
                   5, 7, 3, (6, 12, 13, 15))


def constant(v):
    kind, val = v["kind"]["Literal"]["Scalar"]["Unsigned"]
    require(kind == "Usize")
    return int(val)


def args(item):
    return item["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]


def emit_struct(name, fields):
    rows = [f"structure {name} (c : Carrier) where"]
    for field, (ty, _) in fields:
        rows.append(f"  {field} : {ty}")
    enc = [f"({method}).emit x.{field}" for field, (_, method) in fields]
    rows += ["", f"def {name}.encode (e : Encoding α c) : Encoder α ({name} c) where",
             "  emit x := .fields [", "    " + ",\n    ".join(enc) + "]",
             "  unique := by", "    intro x y h", "    cases x; cases y",
             "    simpa only [Value.fields.injEq,List.cons.injEq,Encoder.same,and_true,",
             f"      {name}.mk.injEq] using h", ""]
    return rows


def emit_enum(name, variants):
    rows = [f"inductive {name} (c : Carrier)"]
    for tag, (ty, _) in variants:
        rows.append(f"  | {tag} (x : {ty})")
    rows += ["", f"def {name}.encode (e : Encoding α c) : Encoder α ({name} c) where",
             "  emit"]
    for i, (tag, (_, method)) in enumerate(variants):
        rows.append(f"    | .{tag} x => .variant {i} [({method}).emit x]")
    rows += ["  unique := by", "    intro x y h", "    cases x <;> cases y <;>",
             "      simp [Encoder.same] at h ⊢ <;> exact h", ""]
    return rows


class Proofs:
    def __init__(self, crate):
        self.c = crate
        self.seen = {}
        self.names = set()
        self.rows = []

    def primitive(self, name):
        return "c." + name, "e." + name

    def kind(self, ty):
        t = self.c.resolve(ty)
        if "Literal" in t:
            typ = t["Literal"]["UInt"]
            return self.primitive({"U32": "uint32", "U64": "uint64"}[typ])
        if "Array" in t:
            element, size = t["Array"]
            require(constant(size) == 2)
            item, op = self.kind(element)
            return f"c.array2 ({item})", f"e.array2 ({op})"
        adt = t["Adt"]
        if adt["id"] == "Tuple":
            pair = adt["generics"]["types"]
            if not pair:
                return "Unit", "unit"
            require(len(pair) == 2 and self.kind(pair[0])[0] == "c.vec (c.gold)"
                    and self.kind(pair[1])[0] == "c.gold", "unknown proof tuple", pair)
            return "(c.vec c.gold × c.gold)", "e.ciphertext"
        idx = adt["id"]["Adt"]
        if idx not in self.seen:
            self.seen[idx] = self.record(self.c.types[idx])
        return self.seen[idx]

    def record(self, d):
        title, kind = path(d), d["kind"]
        if title == "algebra::goldilocks::Goldilocks":
            return self.primitive("gold")
        if title == "algebra::extension::binomial_extension::BinomialExtensionField":
            [e] = args(d)["types"]
            [degree] = args(d)["const_generics"]
            require(self.kind(e)[0] == "c.gold" and constant(degree) == 6, title)
            return self.primitive("extension")
        if title == "pcs::utils::hash::Digest512":
            [field] = kind["Struct"]
            item, n = self.c.resolve(field["ty"])["Array"]
            require(constant(n) == 64 and self.c.resolve(item) == {"Literal": {"UInt": "U8"}})
            return self.primitive("digest")
        if title == "alloc::vec::Vec":
            item, allocator = args(d)["types"]
            require(self.c.ty_name(allocator) == "alloc::alloc::Global", title)
            et, op = self.kind(item)
            return f"c.vec ({et})", f"e.vec ({op})"
        if title == "core::marker::PhantomData":
            require(kind == {"Struct": []})
            return "Unit", "unit"
        name = title.split("::")[-1]
        if title == "snarks::packed_extension_lookup::canonical::mult_gkr::Proof":
            name = "LookupProof"
        if "Struct" in kind:
            fields = [(f["name"], self.kind(f["ty"])) for f in kind["Struct"]]
            require(fields and all(n and n.isidentifier() for n, _ in fields), title)
            if name in ROOTS.values() and name != "WiredPrefixVirtualGkrProof":
                # The profile comparator and parent transcript read the Digest512
                # wrapper and its .0 field. Merkle digests are passed by value.
                require(fields[0] == ("profile_id", self.primitive("digest")), title)
                fields[0] = ("profile_id", ("c.digest", "wrapped e.digest"))
            body = emit_struct(name, fields)
        else:
            options = []
            for i, branch in enumerate(kind["Enum"]):
                n = int(next(iter(branch["discriminant"]["Scalar"].values()))[1])
                require(n == i, title, n, i)
                fs = branch["fields"]
                require(len(fs) <= 1, title)
                result = self.kind(fs[0]["ty"]) if fs else None
                options.append((branch["name"], result))
            if title == "core::option::Option":
                require(options[0] == ("None", None) and len(options) == 2 and options[1][0] == "Some")
                et, op = options[1][1]
                return f"Option ({et})", f"optional ({op})"
            require(title == "pcs::matrix_weighted::whir::MultiRootProof", title)
            body = emit_enum(name, options)
        require(name not in self.names and name.isidentifier(), name)
        self.names.add(name)
        self.rows.extend(["-- " + title, *body])
        return f"{name} c", f"{name}.encode e"


def generate(c, functions, schema=WHIR):
    emit = Proofs(c)
    for key, name in ROOTS.items():
        f = functions[key]
        arg = f["signature"]["inputs"][3]
        reg, ty, mut = c.resolve(arg)["Ref"]
        require(mut == "Shared" and c.ty_name(ty) ==
                "snarks::packed_pbs::canonical::classical::" + name, key)
        require(emit.kind(ty)[0] == name + " c")
    return "\n".join([
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustRepresentation",
        "",
        "@[expose] public section",
        "/-!",
        "# Monomorphized verifier proof types",
        "",
        f"Generated from the four Rust proof arguments by scripts/{schema.generator}.",
        "Fields follow declaration order. The carrier is instantiated with the",
        "concrete Goldilocks, sextic, digest, integer, array and vector types.",
        "Every encoder includes a kernel-checked proof of injectivity.",
        "-/",
        "namespace " + schema.namespace,
        "open HayateRustRepresentation HayateRustCalls",
        "noncomputable section",
        "set_option maxHeartbeats 2400000",
        "variable {α : Type} {c : Carrier}",
        "",
        *emit.rows,
        "end",
        "end " + schema.namespace,
        "",
    ])
