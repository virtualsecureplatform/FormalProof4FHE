"""Close the symbol environment of the retained release MIR operations."""
import json

from .arguments import Operands
from .project import Function, path, require


BASIS = "algebra::extension::binomial_extension::impl::D#1"
FIXED = "algebra::goldilocks::impl::FIXED_LE_BYTES"
SUITE = "pcs::utils::hash::impl::SUITE_ID"
TAG = "pcs::whir::WHIR_POW_DOMAIN_TAG"
PROTOCOL = "snarks::packed_pbs::canonical::"
V16 = PROTOCOL + "PROTOCOL_VERSION_GKR_VIRTUAL"
V17 = PROTOCOL + "PROTOCOL_VERSION_GKR_PREFIX"
METHODS = {PROTOCOL + "impl::from_nand": ".atom mapper",
           PROTOCOL + "statement": ".flag false",
           PROTOCOL + "normalize_general_statement": ".flag true"}


def symbols(term):
    if isinstance(term, dict):
        term = term.values()
    elif isinstance(term, (tuple, list)):
        if term and term[0] == "named":
            return {term[1]}
    else:
        return set()
    return set().union(*(symbols(t) for t in term))


def initializer(c, item):
    fn, args = item["value"]["kind"]["Call"]
    body = c.functions[fn["kind"]["Fun"]["Regular"]]["body"]["Unstructured"]
    require(not args and not body["locals"]["arg_count"] and len(body["body"]) == 1 and
            body["body"][0]["terminator"]["kind"] == "Return", path(item), "initializer")
    return body


def literal(c, item):
    block = initializer(c, item)["body"][0]
    values = [s["kind"]["Assign"] for s in block["statements"] if "Assign" in s["kind"]]
    require(len(values) == 1 and values[0][0]["kind"] == {"Local": 0}, path(item))
    return values[0][1]["Use"][0]["Const"]["kind"]["Literal"]


def trait(c, rust, item, owner, args, file, body):
    """The two algebra definitions are outside the monomorphized crate filter.
    Check the defining source as well as their resolved trait implementations.
    """
    decl = item["src"]["TraitImpl"]
    ref = decl["trait_ref"]
    require(path(c.mod["trait_decls"][ref["id"]]) == owner, path(item))
    require([c.resolve(t) for t in ref["generics"]["types"]] == args, path(item))
    loc = item["item_meta"]["span"]["data"]
    require(c.mod["files"][loc["file_id"]]["name"] == {"Local": file}, path(item))
    lines = (rust / file).read_text().splitlines()
    lo = loc["beg"]["line"] - 1
    require(" ".join(" ".join(lines[lo:lo + body[0]]).split()) == body[1], path(item))


def octets(values):
    return ".bytes " + json.dumps(list(values), separators=(",", ":"))

def generate(c, rust, modules, ts):
    table = {}
    for g in c.mod["global_decls"]:
        if g is None:
            continue
        name = path(g)
        if name in {V16, V17, TAG, SUITE, BASIS, FIXED}:
            require(name not in table, "ambiguous constant", name)
            table[name] = g

    # The extension argument was checked against Goldilocks and D=6.
    gold, ext = [c.resolve(t) for t in ts[:2]]
    trait(c, rust, table[BASIS], "algebra::extension::AbstractExtensionField",
          [ext, gold], "algebra/src/extension/binomial_extension.rs", (1, "const D: usize = D;"))
    trait(c, rust, table[FIXED], "algebra::field::Field", [gold],
          "algebra/src/goldilocks/mod.rs",
          (3, "const FIXED_LE_BYTES: Option<fn(&[Self]) -> &[u8]> = Some(|values| { "
              "bytemuck::cast_slice(<Self as bytemuck::TransparentWrapper<u64>>::peel_slice(values)) });"))
    values = {BASIS: ".word 6", FIXED: ".variant 1 [.fields []]", **METHODS}
    for name in (V16, V17):
        typ, s = literal(c, table[name])["Scalar"]["Unsigned"]
        require(typ == "U32" and 0 <= int(s) < (1 << 32), name)
        values[name] = ".word " + str(int(s))
    suite = literal(c, table[SUITE])["Str"]
    values[SUITE] = octets(suite.encode("utf8"))
    body = initializer(c, table[TAG])
    init = Function("label", TAG, body["body"], body["locals"]["locals"], "", 0)
    tag = Operands(c, init, {}).value(0)
    require(tag and tag[0] == "bytes", TAG)
    values[TAG] = octets(tag[1])
    used = symbols(modules.writes) | symbols(modules.equations)
    for items in modules.values():
        for item in items:
            used.update(symbols(item[5:]))
    require(used == set(values), "unresolved or obsolete symbols", sorted(used ^ set(values)))

    ns = "FormalProof4FHE.HasteBoots.HayateRustSource.Literals"
    lines = ["module", "public import FormalProof4FHE.HasteBoots.HayateRustCalls", "",
             "@[expose] public section",
             "-- Generated from the resolved release globals by scripts/check-hayate-source.py.",
             "namespace " + ns, "open HayateRustCalls", "",
             "-- Method tokens identify Rust callbacks. Only the tag of FIXED_LE_BYTES",
             "-- is read by the MIR projection. Its slice writer is checked separately.",
             "def load {α : Type} (mapper : α) (name : String) : Value α :="]
    for n, v in sorted(values.items()):
        lines.append("  if name = " + json.dumps(n) + " then " + v + " else")
    lines.extend(["  .fields []", "", "end " + ns, ""])
    return "\n".join(lines)
