module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesZero
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace zero
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end zero

namespace packedRounds
def seen : Nat → Nat
  | 3 => 0x2
  | 6 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0xe
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 16 => 0x6
  | 17 => 0xe
  | 18 => 0x6
  | 19 => 0x6
  | 20 => 0xe
  | 21 => 0x6
  | 22 => 0xe
  | 23 => 0xe
  | 24 => 0xe
  | 25 => 0xe
  | 27 => 0xe
  | 28 => 0xe
  | 29 => 0xe
  | 31 => 0xe
  | 33 => 0x1e
  | 35 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end packedRounds

namespace packedVisits
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end packedVisits

namespace round
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end round

namespace zeroRounds
def seen : Nat → Nat
  | 3 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x3e
  | 10 => 0x2
  | 12 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x6
  | 16 => 0x3e
  | 17 => 0x6
  | 18 => 0x6
  | 19 => 0x6
  | 20 => 0x6
  | 22 => 0x6
  | 23 => 0xe
  | 24 => 0x6
  | 26 => 0xe
  | 28 => 0x1e
  | 29 => 0x1e
  | 30 => 0x1e
  | 31 => 0x1e
  | 32 => 0x1e
  | 34 => 0x1e
  | 36 => 0x1e
  | 37 => 0x1e
  | 40 => 0x1e
  | 41 => 0x3e
  | 44 => 0x1e
  | 45 => 0x1e
  | 46 => 0x3e
  | 48 => 0x1e
  | 50 => 0x1e
  | 52 => 0x1e
  | 53 => 0x1e
  | 55 => 0x1e
  | 56 => 0x3e
  | 58 => 0x3e
  | 59 => 0x3e
  | 60 => 0x3e
  | 61 => 0x3e
  | 62 => 0x3e
  | 63 => 0x3e
  | 64 => 0x3e
  | 65 => 0x3e
  | 67 => 0x3e
  | 68 => 0x3e
  | 70 => 0x3e
  | 71 => 0x3e
  | 74 => 0x3e
  | 75 => 0x3e
  | 78 => 0x3e
  | 79 => 0x7e
  | 81 => 0x7e
  | 83 => 0x7e
  | 85 => 0x7e
  | 87 => 0x7e
  | 88 => 0x7e
  | 89 => 0x7e
  | 90 => 0x3e
  | 91 => 0x7e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end zeroRounds

namespace checks
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end checks


end FormalProof4FHE.HasteBoots.HayateRustSource
