module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesReady
public import FormalProof4FHE.HasteBoots.HayateRustInitialization

@[expose] public section
-- Generated from register assignments by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callReadyDirect
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callReadyDirect

namespace callReadyBatch
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callReadyBatch

namespace callReadyPrefix
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callReadyPrefix

namespace callReadyWired
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end callReadyWired

namespace serveDirect
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x3fe
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end serveDirect

namespace serveBatch
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x6e
  | 5 => 0x7e
  | 6 => 0x7e
  | 7 => 0x7e
  | 9 => 0xfc7e
  | 11 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end serveBatch

namespace servePrefix
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x6e
  | 5 => 0x7e
  | 6 => 0x7e
  | 7 => 0x7e
  | 9 => 0xfc7e
  | 11 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end servePrefix

namespace serveWired
def initialized : Nat → Nat
  | 1 => 0xe
  | 3 => 0x6e
  | 5 => 0x7e
  | 6 => 0x7e
  | 7 => 0x7e
  | 9 => 0xfc7e
  | 11 => 0x7e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end serveWired


end FormalProof4FHE.HasteBoots.HayateRustSource
