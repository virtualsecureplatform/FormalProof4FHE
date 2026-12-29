module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist7
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace helper112
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x6
  | 19 => 0x2
  | 20 => 0x16
  | 22 => 0x2
  | 23 => 0x1e
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper112

namespace helper113
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper113

namespace helper114
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper114

namespace tableWorker
def seen : Nat → Nat
  | 7 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 12 => 0x2
  | 13 => 0x2
  | 15 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 20 => 0x2
  | 21 => 0x6
  | 22 => 0x6
  | 23 => 0x6
  | 24 => 0x6
  | 25 => 0x6
  | 26 => 0x6
  | 27 => 0x6
  | 28 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end tableWorker

namespace helper116
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x6
  | 19 => 0x2
  | 20 => 0x16
  | 22 => 0x2
  | 23 => 0x1e
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper116

namespace helper117
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 16 => 0x6
  | 17 => 0x2
  | 18 => 0x6
  | 19 => 0x2
  | 20 => 0x16
  | 22 => 0x2
  | 23 => 0x1e
  | 25 => 0x12
  | 26 => 0x12
  | 27 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper117

namespace tableLeaves
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end tableLeaves

namespace tableBlock
def seen : Nat → Nat
  | 5 => 0x2
  | 9 => 0x4
  | 11 => 0x8
  | 12 => 0xc
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end tableBlock


end FormalProof4FHE.HasteBoots.HayateRustSource
