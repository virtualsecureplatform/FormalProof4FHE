"""Check the AVX-512 permutation behind the two projected SHAKE paths."""

from . import commitment, foreign
from .project import path, reachable, require

PREFIX = "pcs::utils::keccak_avx512::"
INTRINSICS = "core::core_arch::x86::avx512f::"
PATHS = commitment.PATHS + [PREFIX + name for name in
                            ["keccak_f1600_8x", "xor3", "chi_lane", "rol64", "RC"]]
ROTATIONS = (1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43,
             25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
GROUPS = {
    "Keccak": {"keccakEight": 735},
    "KeccakHelpers": {"keccakXor": 807, "keccakChi": 832,
                      **{f"keccakRotate{n}": 808 + i for i, n in enumerate(ROTATIONS)}},
    "KeccakConstants": {"keccakConstants": 896},
}
BODIES = {name: i for group in GROUPS.values() for name, i in group.items()}
UNSAFE = {735, 743, *range(807, 834), *range(849, 875)}


def check_names(defs):
    """Check the actual const generics, which are absent from operand lists."""
    def name(i, value):
        require(defs[i].definition == value, "review Keccak monomorphization", i, value)

    name(735, PREFIX + "keccak_f1600_8x")
    name(743, INTRINSICS + "_mm512_xor_si512")
    name(805, "core::array::impl::into_iter<u64,24>")
    name(806, "core::slice::iter::impl::next<u64>")
    name(807, PREFIX + "xor3")
    name(832, PREFIX + "chi_lane")
    name(833, INTRINSICS + "_mm512_set1_epi64")
    name(849, INTRINSICS + "_mm512_ternarylogic_epi64<150i32>")
    name(874, INTRINSICS + "_mm512_ternarylogic_epi64<210i32>")
    for i, n in enumerate(ROTATIONS):
        name(808+i, PREFIX + f"rol64<{n}i32>")
        name(850+i, INTRINSICS + f"_mm512_rol_epi64<{n}i32>")


def graph(c, helper, resolve):
    def targets(name):
        f, _ = helper(c, name, BODIES[name])
        out = []
        for j in reachable(f):
            kind = f.blocks[j]["terminator"]["kind"]
            if "Call" in kind:
                out.append(resolve(c, kind["Call"]["call"]["func"]["Regular"]["kind"]))
        return out

    require(set(targets("keccakEight")) == {743, 805, 806, *range(807, 834)},
            "review 8-way permutation callees")
    require(targets("keccakXor") == [849] and targets("keccakChi") == [874],
            "review ternary wrappers")
    for i, n in enumerate(ROTATIONS):
        require(targets(f"keccakRotate{n}") == [850+i], "review rotation wrapper", n)

    g = c.mod["global_decls"][203]
    fn, args = g["value"]["kind"]["Call"]
    decl = c.functions[896]
    sig = decl["signature"]
    require(not args and fn["kind"] == {"Fun": {"Regular": 896}} and
            path(g) == path(decl) == PREFIX + "RC" and
            not sig["is_unsafe"] and not sig["inputs"] and
            foreign.rust_type(c, g["ty"]) == foreign.rust_type(c, sig["output"]) == "[u64;24]" and
            targets("keccakConstants") == [], "review round constants")
