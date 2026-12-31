"""Read all globals reached by release ULLBC, including unmonitored operands."""

from . import literals, ullbc
from .project import path, require
from .proofs import args, constant

MODULUS = "algebra::goldilocks::impl::MODULUS_VALUE"
PACKED = "pcs::matrix_weighted::whir::impl::"
NAMES = {
    4: MODULUS,
    5: literals.BASIS,
    7: literals.V16,
    17: literals.SUITE,
    41: literals.V17,
    96: PACKED + "ACCUMULATOR_DOMAIN",
    156: PACKED + "RELATION_DOMAIN",
    250: "core::num::impl::MAX",
    324: literals.TAG,
    385: literals.FIXED,
}
EXTERNAL = {4, 5, 250, 385}


def references(obj):
    if isinstance(obj, list):
        for x in obj:
            yield from references(x)
    if isinstance(obj, dict):
        if "ty" in obj and isinstance(obj.get("kind"), dict) and "Global" in obj["kind"]:
            yield obj["kind"]["Global"]["id"], obj["ty"]
        for x in obj.values():
            yield from references(x)


def declaration(c, idx, names=NAMES, opaque=EXTERNAL):
    g = c.mod["global_decls"][idx]
    require(g["def_id"] == idx and g["global_kind"] == "NamedConst" and
            path(g) == names[idx], "static declaration", idx)
    f, arg = g["value"]["kind"]["Call"]
    n = f["kind"]["Fun"]["Regular"]
    fn = c.mod["fun_decls"][n]
    require(fn["def_id"] == n and fn["is_global_initializer"] == idx and not arg and
            (fn["body"] == "Opaque") == (idx in opaque), "static initializer", idx)
    return g


def external(c, rust, table, usize_max=250, gold_id=2):
    # literals.generate checks the source and trait for the extension
    # dimension and the callback. Check the additional constants here.
    usize = {"Literal": {"UInt": "Usize"}}
    require(c.resolve(table[5]["ty"]) == c.resolve(table[usize_max]["ty"]) == usize and
            c.resolve(table[usize_max]["item_meta"]["name"][-2]["Impl"]["Ty"]["skip_binder"]) == usize,
            "usize constants")
    extent, = args(table[5])["const_generics"]
    require(constant(extent) == 6, "extension dimension")
    require(c.resolve(table[4]["ty"]) == {"Literal": {"UInt": "U64"}}, "modulus type")
    gold, = args(table[5])["types"]
    require(ullbc.adt_id(c, gold) == gold_id, "extension base")
    literals.trait(c, rust, table[4], "algebra::field::Field", [c.resolve(gold)],
                   "algebra/src/goldilocks/mod.rs",
                   (1, "const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;"))
    directory = rust / "algebra/src/modulus"
    require("pub use goldilocks::{GoldilocksModulus, P as GOLDILOCKS_P, to_canonical_u64};"
            in (directory / "mod.rs").read_text().splitlines() and
            "pub const P: u64 = 0xFFFF_FFFF_0000_0001;"
            in (directory / "goldilocks/mod.rs").read_text().splitlines(), "modulus definition")


def check_use(c, table, idx, ty):
    expected = table[idx]["ty"]
    if idx == 385:
        # The use carries its own monomorphized Option declaration.
        alias = ullbc.copy_layout(c, expected, ty)
        require(alias is not None and alias[2:] == (1367, 1324), "callback storage")
    else:
        require(ullbc.type_key(c, ty) == ullbc.type_key(c, expected), "static type", idx)


def generate(c, rust, modules, *, names=NAMES, opaque=EXTERNAL, usize_max=250, gold_id=2):
    uses = [(i, t) for group in modules.values() for f, *_ in group
            for bb in ullbc.reachable(f) for i, t in references(f.blocks[bb])]
    require({i for i, _ in uses} == set(names), "static inventory")
    table = {i: declaration(c, i, names, opaque) for i in names}
    external(c, rust, table, usize_max, gold_id)
    for i, ty in uses:
        check_use(c, table, i, ty)
    lines = ["def initializerSteps : Nat → Option (List Step)"]
    for i, g in table.items():
        if i in opaque:
            continue
        block = literals.initializer(c, g)["body"][0]
        require(not list(references(block)), "nested global initializer", i)
        steps = ",\n      ".join(ullbc.step(s) for s in block["statements"])
        lines.append(f"  | {i} => some [\n      {steps}]")
    lines.append("  | _ => none")
    return ullbc.module([], lines)
