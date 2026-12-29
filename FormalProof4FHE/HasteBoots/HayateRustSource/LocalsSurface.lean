module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksSurface
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace callDirect
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .unary .shared (.unary .deref (.reg 1))
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 7 => .unary .shared (.unary .deref (.reg 3))
  | 8 => .unary .shared (.unary .deref (.reg 4))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 5,.reg 6,.reg 7,.reg 8]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callDirect

namespace callBatch
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .unary .shared (.unary .deref (.reg 1))
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 7 => .unary .shared (.unary .deref (.reg 3))
  | 8 => .unary .shared (.unary .deref (.reg 4))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 5,.reg 6,.reg 7,.reg 8]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callBatch

namespace callPrefix
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .unary .shared (.unary .deref (.reg 1))
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 7 => .unary .shared (.unary .deref (.reg 3))
  | 8 => .unary .shared (.unary .deref (.reg 4))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 5,.reg 6,.reg 7,.reg 8]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callPrefix

namespace callWired
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .unary .shared (.unary .deref (.reg 1))
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 7 => .unary .shared (.unary .deref (.reg 3))
  | 8 => .unary .shared (.unary .deref (.reg 4))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 5,.reg 6,.reg 7,.reg 8]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callWired


end FormalProof4FHE.HasteBoots.HayateRustSource
