module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist1
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace matrixDigest
def seen : Nat → Nat
  | 11 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0xe
  | 18 => 0xe
  | 19 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end matrixDigest

namespace helper17
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper17

namespace helper18
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper18

namespace helper19
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper19

namespace helper20
def seen : Nat → Nat
  | 40 => 0x2
  | 44 => 0x2
  | 47 => 0x6
  | 58 => 0x4
  | 61 => 0x4
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper20

namespace helper21
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper21

namespace helper22
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 12 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 19 => 0x2
  | 21 => 0x2
  | 22 => 0x2
  | 23 => 0x2
  | 24 => 0x2
  | 25 => 0x2
  | 26 => 0x2
  | 27 => 0x2
  | 28 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 32 => 0x2
  | 33 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | 36 => 0x2
  | 37 => 0x2
  | 38 => 0x2
  | 39 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper22

namespace inputBind
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x6
  | 9 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 20 => 0x2
  | 22 => 0x2
  | 23 => 0x2
  | 24 => 0x2
  | 25 => 0x2
  | 26 => 0x6
  | 28 => 0x2
  | 30 => 0x6
  | 31 => 0x6
  | 32 => 0x6
  | 33 => 0x6
  | 34 => 0x6
  | 35 => 0x6
  | 37 => 0x6
  | 39 => 0xe
  | 40 => 0x6
  | 43 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end inputBind

namespace knownPoint
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 11 => 0x2
  | 12 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 17 => 0x6
  | 19 => 0x6
  | 20 => 0x6
  | 22 => 0x6
  | 24 => 0x6
  | 26 => 0xe
  | 27 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end knownPoint

namespace switchOracles
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 11 => 0x2
  | 12 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 20 => 0x2
  | 22 => 0x2
  | 24 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end switchOracles

namespace stackDigest
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 12 => 0x2
  | 14 => 0x6
  | 15 => 0x2
  | 17 => 0xe
  | 19 => 0xe
  | 20 => 0x1e
  | 21 => 0x1e
  | 22 => 0x3e
  | 23 => 0x3e
  | 24 => 0x7e
  | 25 => 0xfe
  | 26 => 0xfe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end stackDigest

namespace slotDigests
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end slotDigests

namespace helper28
def seen : Nat → Nat
  | 13 => 0xc
  | 32 => 0xc
  | 88 => 0x4
  | 89 => 0x4
  | 90 => 0x4
  | 91 => 0x4
  | 92 => 0x4
  | 94 => 0x4
  | 95 => 0x4
  | 96 => 0x4
  | 98 => 0xc
  | 99 => 0xc
  | 100 => 0xc
  | 101 => 0xc
  | 102 => 0xc
  | 103 => 0xc
  | 105 => 0xc
  | 106 => 0xc
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper28

namespace knownLoop
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end knownLoop

namespace extractLoop
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end extractLoop

namespace directPreflight
def seen : Nat → Nat
  | 28 => 0x2
  | 30 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end directPreflight


end FormalProof4FHE.HasteBoots.HayateRustSource
