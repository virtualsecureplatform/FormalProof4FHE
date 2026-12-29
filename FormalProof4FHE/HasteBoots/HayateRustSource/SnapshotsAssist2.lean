module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist2
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace multChild
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 7 => 0x2
  | 9 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 16 => 0x6
  | 17 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end multChild

namespace topProducts
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end topProducts

namespace startProducts
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x6
  | 7 => 0x6
  | 9 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end startProducts

namespace productLayers
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end productLayers

namespace lookupFinish
def seen : Nat → Nat
  | 3 => 0x2
  | 4 => 0x2
  | 5 => 0x2
  | 7 => 0x6
  | 9 => 0xa
  | 11 => 0x6
  | 13 => 0x1a
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end lookupFinish

namespace directUsed
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end directUsed

namespace helper38
def seen : Nat → Nat
  | 32 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper38

namespace helper39
def seen : Nat → Nat
  | 15 => 0x2
  | 20 => 0x2
  | 23 => 0x2
  | 27 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper39

namespace helper40
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x6
  | 7 => 0x6
  | 10 => 0x6
  | 13 => 0x6
  | 15 => 0x6
  | 16 => 0x6
  | 17 => 0x6
  | 18 => 0x6
  | 19 => 0x6
  | 21 => 0x6
  | 23 => 0x6
  | 24 => 0x6
  | 26 => 0x6
  | 27 => 0x6
  | 28 => 0x6
  | 29 => 0x6
  | 30 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper40

namespace beginDeferred
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x6
  | 6 => 0x6
  | 7 => 0x6
  | 9 => 0xe
  | 11 => 0x16
  | 13 => 0xe
  | 15 => 0x36
  | 17 => 0x76
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end beginDeferred

namespace plainGamma
def seen : Nat → Nat
  | 3 => 0x8
  | 4 => 0x8
  | 5 => 0x8
  | 7 => 0xa
  | 8 => 0x8
  | 11 => 0xa
  | 12 => 0xa
  | 14 => 0xa
  | 16 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end plainGamma

namespace liftGamma
def seen : Nat → Nat
  | 4 => 0x2
  | 5 => 0x2
  | 7 => 0x22
  | 8 => 0x22
  | 9 => 0x22
  | 11 => 0x26
  | 12 => 0x22
  | 15 => 0x26
  | 16 => 0x26
  | 18 => 0x26
  | 20 => 0x2e
  | 22 => 0x3e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end liftGamma

namespace helper44
def seen : Nat → Nat
  | 9 => 0xfe
  | 25 => 0x2
  | 27 => 0x2
  | 29 => 0x2
  | 32 => 0x6
  | 33 => 0xe
  | 34 => 0xe
  | 35 => 0xe
  | 36 => 0xe
  | 37 => 0x1e
  | 39 => 0x1e
  | 41 => 0x1e
  | 42 => 0x1e
  | 43 => 0x1e
  | 44 => 0x1e
  | 45 => 0x1e
  | 46 => 0x1e
  | 47 => 0x1e
  | 48 => 0x1e
  | 49 => 0xfe
  | 50 => 0x1e
  | 51 => 0x1e
  | 52 => 0x1e
  | 53 => 0x1e
  | 54 => 0x1e
  | 55 => 0x1e
  | 56 => 0x1e
  | 57 => 0x1e
  | 58 => 0x1e
  | 59 => 0xfe
  | 60 => 0x3e
  | 61 => 0x1e
  | 62 => 0xfe
  | 63 => 0x7e
  | 65 => 0x1e
  | 66 => 0xfe
  | 67 => 0x7e
  | 69 => 0x1e
  | 70 => 0x7e
  | 71 => 0x1e
  | 73 => 0x7e
  | 74 => 0x1e
  | 76 => 0x7e
  | 77 => 0x1e
  | 78 => 0x7e
  | 79 => 0x1e
  | 80 => 0x1e
  | 81 => 0x7e
  | 83 => 0x1e
  | 85 => 0x1e
  | 86 => 0x7e
  | 88 => 0x1e
  | 89 => 0x1e
  | 90 => 0x7e
  | 91 => 0x7e
  | 92 => 0x1e
  | 93 => 0x1e
  | 95 => 0x7e
  | 96 => 0x7e
  | 97 => 0x1e
  | 98 => 0x7e
  | 99 => 0x7e
  | 100 => 0x1e
  | 101 => 0x7e
  | 102 => 0x7e
  | 103 => 0x7e
  | 104 => 0x1e
  | 105 => 0x7e
  | 107 => 0x7e
  | 108 => 0xfe
  | 109 => 0x1e
  | 110 => 0x7e
  | 111 => 0xfe
  | 112 => 0x1e
  | 114 => 0xfe
  | 115 => 0x1e
  | 117 => 0xfe
  | 118 => 0x1e
  | 119 => 0xfe
  | 120 => 0xfe
  | 121 => 0xfe
  | 122 => 0xfe
  | 123 => 0x1fe
  | 124 => 0x1fe
  | 125 => 0x1fe
  | 126 => 0x1fe
  | 127 => 0x1fe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper44

namespace helper45
def seen : Nat → Nat
  | 3 => 0x2
  | 4 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper45

namespace stackedPreflight
def seen : Nat → Nat
  | 28 => 0x2
  | 30 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end stackedPreflight

namespace stackedUsed
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end stackedUsed


end FormalProof4FHE.HasteBoots.HayateRustSource
