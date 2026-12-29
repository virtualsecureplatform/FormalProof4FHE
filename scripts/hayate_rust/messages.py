"""Build a serializer per transcript label from all its monomorphized calls.

The signature and the operand must agree. All occurrences of one label
must use the same wire layout. The second pass in encoding.py checks the
Rust serializer bodies against the fields used by this projection.
"""
from .encoding import RECORDS
from .project import path, require
from .proofs import args, constant

APPEND = "helper::transcript::impl::append_message"
NAMES = {
    "BEEP fold even evals v1": "beepEven",
    "HasteBoots Fused Batched Virtual-CMux Role-0 v16": "fusedMain",
    "HasteBoots Fused Batched Virtual-Input Role-2 v16": "batchKey",
    "HasteBoots LiftWHIR multi-root v3": "lifted",
    "HasteBoots Virtual-CMux Role-0 v16": "directMain",
    "HasteBoots deferred multi-stage WHIR claims v1": "claim",
    "HasteBoots fused K-gate Role-0 virtual decomposition v17-ro": "borrowPrefix",
    "HasteBoots fused K-gate Role-2 virtual decomposition v16": "borrowBatch",
    "HasteBoots fused Role-0 GKR per-gate evals v17-ro": "mainEvals",
    "HasteBoots fused Role-0 shared-key hadamard evals v16": "mainProduct",
    "HasteBoots fused Role-2 GKR per-gate evals v16": "keyEvals",
    "HasteBoots fused Role-2 shared-key product evals v16": "keyProduct",
    "HasteBoots fused Role-2 virtual input digit evals v16": "batchInput",
    "HasteBoots merkle hash suite v1": "suite",
    "HasteBoots packed relation v1": "packedRelation",
    "HasteBoots prefix-acc fused monomial v17": "prefixInit",
    "HasteBoots prefix-acc fused monomial values v17": "prefixEvals",
    "HasteBoots v17 fused Role-0 shared-key hadamard evals": "prefixProduct",
    "HasteBoots v17 prefix-acc fused multi-pbs v1": "prefixMain",
    "HasteBoots virtual-cmux accumulator v16": "cmuxHead",
    "HasteBoots virtual-cmux monomial product v16": "monomialHead",
    "HasteBoots virtual-input key switch v16": "directKey",
    "HasteBoots virtual-input radix decomposition v16": "radix",
    "HasteBoots whir canonical packed relation v1": "relation",
    "LiftWHIR BEEP batch DEEP evals v2": "beepLift",
    "LiftWHIR VEIL 2026-448 batch tail v1": "veilTail",
    "LiftWHIR VEIL ZK BEEP extra mask deep evals v1": "veilDeep",
    "LiftWHIR VEIL ZK blinded y_eval_otp v1": "veilBlind",
    "LiftWHIR VEIL ZK combined tail v1": "veilCombined",
    "LiftWHIR VEIL ZK mask commit v3": "veilCommit",
    "LiftWHIR ZK BatchFold mask commit v1": "veilBatchCommit",
    "LiftWHIR ZK BatchFold mask eval v1": "veilBatchEval",
    "LiftWHIR batch DEEP evals": "liftFirst",
    "LiftWHIR batch DEEP evals round 2": "liftSecond",
    "LiftWHIR deferred cross evals v1": "liftCross",
    "LiftWHIR deferred row evals v1": "rowValues",
    "LiftWHIR deferred row layouts v1": "rowLayouts",
    "LiftWHIR sparse BatchFold polynomial v1": "batchPoly",
    "Mult-GKR HyperPlonk ZK mask root v1": "maskRoot",
    "Mult-GKR child evals v1": "children",
    "Mult-GKR sumcheck poly v1": "cubic",
    "Mult-GKR terminal sources v1": "sources",
    "Mult-GKR top evals v1": "top",
    "WHIR BEEP ood evals v2": "beepPlain",
    "WHIR PoW nonce v1": "nonce",
    "WHIR ZK instance v3": "hiddenInstance",
    "WHIR deferred cross evals v1": "plainCross",
    "WHIR deferred stage virtual NTT v1": "transform",
    "WHIR final poly v1": "finalPoly",
    "WHIR ood eval v1": "ood",
    "WHIR round root v1": "roundRoot",
    "WHIR shared ZK blinded sigma_otp v1": "sigma",
    "WHIR shared ZK mask v1": "mask",
    "WHIR shared multi-root instance v2": "plain",
    "WHIR sumcheck poly v1": "sumPoly",
    "canonical key-switch virtual input digit evals v16": "oneInput",
    "canonical key-switch virtual known input v16": "oneProduct",
    "canonical mult-gkr extension lookups v1": "requests",
    "canonical mult-gkr multiplicities v1": "multiplicities",
    "canonical mult-gkr virtual linear v1": "linear",
    "classical trusted profile": "trusted",
    "deferred multi-stage WHIR child v1": "deferred",
    "extension lookup algebra transcript": "algebra",
    "extension lookup multiplicities": "counts",
    "extension lookup parent seed": "parentSeed",
    "packed canonical backend extension tuple lookup v1": "backend",
    "packed canonical virtual decomposition pair interior borrow roots v16": "pairRoots",
    "packed canonical virtual decomposition single interior borrow roots v16": "keyRoots",
    "packed claimed sum": "claimed",
    "packed relation terminal values": "terminals",
    "packed round": "packedRound",
    "packed sumcheck v1": "packedStart",
    "packed zero first message": "packedFirst",
    "packed zerocheck v1": "packedZero",
    "shared lookup challenge request": "lookupCount",
    "virtual-cmux accumulator terminal values v16": "cmux",
    "virtual-cmux monomial terminal values v16": "monomial",
}
NAMESPACE = "FormalProof4FHE.HasteBoots.HayateRustSource.Messages"
CONFIG = {
    "snarks::packed_key_switch::Config": "SwitchConfig",
    "snarks::packed_decomposition::Config": "RadixConfig",
    "snarks::packed_pbs::Config": "PbsConfig",
    "snarks::packed_tuple_lookup::Config": "TableConfig",
}


def sequence(code):
    return "(l.tuple [" + ", ".join(code) + "])"


def vector(code):
    return "l.octets" if code == "l.byte" else f"(l.list {code})"


class Formats:
    def __init__(self, c):
        self.c = c
        self.structs = {}
        self.fields = {}
        self.sites = []

    def ty(self, ty):
        t = self.c.resolve(ty)
        if "Ref" in t:
            _, target, mode = t["Ref"]
            require(mode == "Shared")
            return self.ty(target)
        if "Literal" in t:
            n = t["Literal"]["UInt"]
            return {"U8": "l.byte", "U32": "l.word32", "U64": "l.word64",
                    "Usize": "l.usize"}[n]
        if "Slice" in t:
            return vector(self.ty(t["Slice"]))
        if "Array" in t:
            target, n = t["Array"]
            code = self.ty(target)
            if code == "l.byte":
                return f"(l.fixed {constant(n)})"
            return f"(l.array {constant(n)} {code})"
        adt = t["Adt"]
        if adt["id"] == "Tuple":
            return sequence(map(self.ty, adt["generics"]["types"]))
        if adt["id"] == {"Builtin": "Str"}:
            return "l.text"
        return self.record(self.c.types[adt["id"]["Adt"]])

    def record(self, d):
        key, kind = path(d), d["kind"]
        if key == "alloc::vec::Vec":
            a, b = args(d)["types"]
            require(self.c.ty_name(b) == "alloc::alloc::Global", key)
            return vector(self.ty(a))
        if key == "core::option::Option":
            none, some = kind["Enum"]
            require(none["name"] == "None" and not none["fields"] and some["name"] == "Some")
            [item] = some["fields"]
            return "(l.opt " + self.ty(item["ty"]) + ")"
        if key == "algebra::extension::binomial_extension::BinomialExtensionField":
            [target] = args(d)["types"]
            [degree] = args(d)["const_generics"]
            require(self.ty(target) == "l.prime" and constant(degree) == 6, key)
            return "l.ext"
        primitive = {
            "pcs::classical_profile::ClassicalProfile": "l.descriptor",
            "pcs::utils::hash::Digest512": "l.digest",
            "alloc::string::String": "l.text",
            "algebra::goldilocks::Goldilocks": "l.prime",
        }
        if key in primitive:
            return primitive[key]
        names = RECORDS[key].split()
        if key == "algebra::matrix_weighted::Matrix":
            [field] = args(d)["types"]
            require(kind == "Opaque" and self.ty(field) == "l.prime", key)
            code = sequence(["l.usize", vector("l.prime")])
        else:
            fields = kind["Struct"]
            require([f["name"] for f in fields] == names, key)
            code = sequence(self.ty(f["ty"]) for f in fields)
        name = "visit" + CONFIG.get(key, key.split("::")[-1])
        require(self.structs.setdefault(key, (name, code)) == (name, code), key)
        return f"({name} l)"

    def scan(self, f, selected, arguments):
        for bb, (_, index, name, _) in selected.items():
            if name != APPEND:
                continue
            call = f.blocks[bb]["terminator"]["kind"]["Call"]["call"]
            slot = call["func"]["Regular"]["kind"]["Fun"]["Regular"]
            callee = self.c.functions[slot]
            require(path(callee) == APPEND, name)
            ty = self.ty(callee["signature"]["inputs"][2])
            require(ty == self.ty(call["args"][2]["Move"]["ty"]), f.key, bb)
            operands, _ = arguments[bb]
            require(len(operands) == 3 and operands[1][0] == "bytes", f.key, bb)
            label = bytes(operands[1][1]).decode()
            tag = NAMES[label]
            require(self.fields.setdefault(tag, ty) == ty, label)
            self.sites.append((f.key, index, tag))


def generate(c, modules):
    out = Formats(c)
    for group in modules.values():
        for f, _, _, selected, _, arguments, _ in group:
            out.scan(f, selected, arguments)
    tags = list(NAMES.values())
    require(len(tags) == len(set(tags)) and set(tags) == set(out.fields), "message labels")
    require(len(out.sites) == len({s[:2] for s in out.sites}), "append sites")
    require(set(RECORDS) == set(out.structs), "record coverage")
    lines = [
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustFilter",
        "", "@[expose] public section",
        "-- Generated from the monomorphized release append_message signatures.",
        "namespace " + NAMESPACE, "", "open HayateRustCalls HayateRustFilter",
        "open HayateRustOffsets (post)", "",
        "set_option maxRecDepth 16000", "set_option maxHeartbeats 5000000", "",
        "inductive Tag where",
        *("  | " + tag for tag in tags),
        "  deriving DecidableEq, Repr", "",
        "def Tag.label : Tag → String",
        *(f'  | .{n} => "{s}"' for s, n in NAMES.items()), "",
        "def tags : List Tag := [", "  " + ",\n  ".join("." + t for t in tags) + "]", "",
        "def lookup (s : String) := tags.find? (fun t => t.label == s)", "",
        "theorem recognized (k : Tag) : lookup k.label = some k := by",
        "  cases k <;> decide +kernel", "",
        "theorem unique {a b : Tag} (h : a.label = b.label) : a = b := by",
        "  exact Option.some.inj ((recognized a).symm.trans ((congrArg lookup h).trans",
        "    (recognized b)))", "",
        "structure Language (F : Type) where",
        *("  " + n + " : F" for n in ["byte", "word32", "word64", "usize", "prime", "ext",
                                      "digest", "descriptor", "text", "octets"]),
        "  fixed : Nat → F", "  list : F → F", "  array : Nat → F → F",
        "  opt : F → F", "  tuple : List F → F", "",
        "variable {F : Type} (l : Language F)", "",
    ]
    for title, (method, code) in out.structs.items():
        lines += ["-- " + title, f"def {method} : F :=", f"  {code}", ""]
    lines += ["def format : Tag → F"]
    lines += [f"  | .{k} => {out.fields[k]}" for k in tags]
    lines += ["", "def sites : List (Nat × Nat × Tag) := [",
              "  " + ",\n  ".join(f"({n}.id,{i},.{k})" for n, i, k in out.sites) + "]", "",
              """def onSite (site : Site) (k : Tag) :=
  match site.target, site.operands with
  | .foreign name, [.hole :: .bytes bs :: _] => name == post && bs == bytes k.label
  | _,_ => false

theorem confirmed : sites.all (fun (i,j,k) => onSite ((library i).sites j) k) = true := by
  decide +kernel

theorem actual {α : Type} {m : Model α} {c a : Call α} {r : Local α}
    {i j : Nat} {k : Tag} (mem : (i,j,k) ∈ sites)
    (h : Bound m a r ((library i).sites j) j c) :
    c.arg 1 = .bytes (bytes k.label) := by
  have test : onSite ((library i).sites j) k = true := List.all_eq_true.mp confirmed _ mem
  have args := h.2.2
  unfold onSite at test
  generalize ((library i).sites j).operands = es at test args
  split at test
  next _ bs _ _ _ =>
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.2]
    exact args.1
  contradiction""", "", "end " + NAMESPACE, ""]
    return "\n".join(lines)
