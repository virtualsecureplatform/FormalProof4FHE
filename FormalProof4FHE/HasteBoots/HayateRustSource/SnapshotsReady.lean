module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesReady
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callReadyDirect
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callReadyDirect

namespace callReadyBatch
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callReadyBatch

namespace callReadyPrefix
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callReadyPrefix

namespace callReadyWired
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end callReadyWired

namespace serveDirect
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end serveDirect

namespace serveBatch
def seen : Nat → Nat
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 9 => 0x6
  | 11 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end serveBatch

namespace servePrefix
def seen : Nat → Nat
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 9 => 0x6
  | 11 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end servePrefix

namespace serveWired
def seen : Nat → Nat
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 9 => 0x6
  | 11 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end serveWired


end FormalProof4FHE.HasteBoots.HayateRustSource
