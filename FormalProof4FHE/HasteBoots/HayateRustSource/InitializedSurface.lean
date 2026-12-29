module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesSurface
public import FormalProof4FHE.HasteBoots.HayateRustInitialization

@[expose] public section
-- Generated from register assignments by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callDirect
def initialized : Nat → Nat
  | 1 => 0x1e
  | 3 => 0x1fe
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callDirect

namespace callBatch
def initialized : Nat → Nat
  | 1 => 0x1e
  | 3 => 0x1fe
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callBatch

namespace callPrefix
def initialized : Nat → Nat
  | 1 => 0x1e
  | 3 => 0x1fe
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callPrefix

namespace callWired
def initialized : Nat → Nat
  | 1 => 0x1e
  | 3 => 0x1fe
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callWired


end FormalProof4FHE.HasteBoots.HayateRustSource
