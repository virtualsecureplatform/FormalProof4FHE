module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesSurface
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callDirect
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callDirect

namespace callBatch
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callBatch

namespace callPrefix
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callPrefix

namespace callWired
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callWired


end FormalProof4FHE.HasteBoots.HayateRustSource
