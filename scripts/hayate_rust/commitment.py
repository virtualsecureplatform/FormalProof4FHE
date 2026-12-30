"""Audit the base commitment called by the projected benchmark."""

from . import foreign
from .project import path, reachable, require


ROOT = "reduction::bench::projected"
PATHS = [
    "pcs::utils::merkle_tree", "pcs::utils::hash",
    "algebra::goldilocks", "algebra::modulus::goldilocks",
    "pcs::utils::keccak_avx512::shake256_merkle_node_tagged_8x",
    "pcs::utils::keccak_avx512::shake256_8x",
    "pcs::utils::keccak_avx512::extract_8x64",
]
GROUPS = {
    "CommitRows": {"commitBase": 4, "commitRow": 116, "commitOracle": 23,
                   "commitBuffers": 297, "commitReserve": 649},
    "CommitLeaves": {"commitBatch": 300},
    "CommitTree": {"treeNew": 125, "treeGenerate": 127, "treeBuild": 306,
                   "treeDepth": 508, "treeSize": 509, "treeInit": 510,
                   "treeRoot": 512, "treeDefault": 119},
    "CommitLayers": {"treeLayers": 511, "treeWrite": 661, "treeWide": 811,
                     "treePair": 834, "treeNarrow": 814},
    "CommitHash": {"treeScalar": 827, "treePacked": 824, "treeUnwrap": 841,
                   "treeWrap": 843, "treeFallback": 845},
    "CommitTagged": {"treeTagged": 836},
    "ShakeSqueeze": {"squeezeEight": 741},
    "ShakeWide": {"absorbEight": 652, "evenLength": 802},
}
BODIES = {name: i for group in GROUPS.values() for name, i in group.items()}
UNSAFE = {652, 734, 735, 739, 741, 743, 744, 806, 836}
SHARED = {297, 300, 811, 814}
CLOSURES = [(21, 1, 116), (124, 1, 297), (124, 2, 300), (491, 0, 649),
            (753, 1, 811), (754, 1, 814), (823, 0, 834), (835, 0, 841),
            (837, 0, 843), (838, 0, 845), (733, 1, 802)]
STUBS = {811: "merkle_tree", 814: "merkle_tree", 834: "merkle_tree",
         841: "hash", 843: "hash", 845: "hash", 802: "keccak_avx512"}
HASH = "pcs::utils::hash::Shake256Hash"
SUFFIXES = {811: f"::call<{HASH}>", 814: f"::call<{HASH}>", 834: f"::call_mut<{HASH}>"}


def closure_line(c, d, rust):
    """These dependency callbacks carry only a signature span. Audit their MIR separately."""
    file = STUBS[d["def_id"]]
    span = d["item_meta"]["span"]["data"]
    filename = c.mod["files"][span["file_id"]]["name"]["Local"]
    require(filename == f"pcs/src/utils/{file}.rs", "review commitment closure", path(d))
    return (rust / filename).read_text().splitlines()[span["beg"]["line"] - 1]


def inspect_graph(c, helper, resolve):
    """Only the checked encoder, field and hash interfaces cross the module boundary."""
    def targets(f):
        for i in reachable(f):
            end = f.blocks[i]["terminator"]["kind"]
            if "Call" in end:
                yield i, resolve(c, end["Call"]["call"]["func"]["Regular"]["kind"])

    bench, _ = helper(c, "bench", 0)
    require(bench.full_name == "hayate_codes::" + ROOT
            and [(i, j) for i, j in targets(bench) if j == BODIES["commitBase"]] == [(6, 4)],
            "review projected base call")
    other = set()
    for name, i in BODIES.items():
        body, _ = helper(c, name, i)
        for _, j in targets(body):
            d = c.functions[j]
            if (d["item_meta"]["is_local"] or path(d).startswith(("pcs::", "algebra::"))) \
                    and j not in BODIES.values():
                other.add(j)
    require(other == {52, 142, 145, 192, 294, 330, 502, 735}, "review commitment callees", other)
    require(path(c.functions[735]) == "pcs::utils::keccak_avx512::keccak_f1600_8x",
            "review uniform and tagged permutation target")


def layouts(c, verify, words, hashing):
    def fields(crate, i):
        return [(f["name"], foreign.rust_type(crate, f["ty"]))
                for f in crate.types[i]["kind"]["Struct"]]

    for i, ref, j in [(6, verify, 6), (9, words, 4), (12, hashing, 1), (28, verify, 33)]:
        require(path(c.types[i]) == path(ref.types[j]) and fields(c, i) == fields(ref, j),
                "commitment and verifier disagree on field layout", i, j)
    vec = "alloc::vec::Vec"
    alloc = "alloc::alloc::Global"
    dig = "pcs::utils::hash::Digest512"
    pair = f"&[({dig},{dig});8]"
    lane = f"{vec}<algebra::goldilocks::Goldilocks,{alloc}>"
    rows = f"{vec}<{lane},{alloc}>"
    require(path(c.types[5]) == "hayate_codes::reduction::Oracle" and fields(c, 5) == [
        ("tree", f"pcs::utils::merkle_tree::MerkleTree<{HASH}>"), ("lanes", rows)],
        "review projected oracle")
    require(path(c.types[25]) == "pcs::utils::merkle_tree::MerkleTree" and fields(c, 25) == [
        ("depth", "usize"), ("root", dig), ("tree", f"{vec}<{dig},{alloc}>"), ("input_size", "usize")],
        "review flat Merkle tree")
    for i, captured in {
        45: ["&hayate_codes::reduction::Stage"], 88: ["&" + rows], 89: ["&" + rows],
        259: ["&" + rows], 324: ["&usize"], 331: ["&u8"], 335: ["&u8"], 339: [f"&[{dig}]"],
        341: [pair], 342: ["&[[u8;64];8]"], 343: ["&u8", "&u32", pair],
    }.items():
        require(fields(c, i) == [(None, ty) for ty in captured], "review captured fields", i)
    for i in (57, 78):
        require(path(c.types[i]) == "core::ops::range::Range" and
                [f[0] for f in fields(c, i)] == ["start", "end"], "review commitment range", i)
    bits = c.mod["global_decls"][65]
    ty = bits["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"]
    require(path(bits) == "core::num::impl::BITS" and
            foreign.rust_type(c, ty) == "usize" and foreign.rust_type(c, bits["ty"]) == "u32",
            "review usize::BITS")
