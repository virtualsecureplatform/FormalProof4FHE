module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksReady
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace callReadyDirect
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .unary .shared (.unary .deref (.reg 1))
  | 5 => .unary .shared (.unary .deref (.reg 2))
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5,.reg 6]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callReadyDirect

namespace callReadyBatch
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .unary .shared (.unary .deref (.reg 1))
  | 5 => .unary .shared (.unary .deref (.reg 2))
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5,.reg 6]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callReadyBatch

namespace callReadyPrefix
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .unary .shared (.unary .deref (.reg 1))
  | 5 => .unary .shared (.unary .deref (.reg 2))
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5,.reg 6]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callReadyPrefix

namespace callReadyWired
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .unary .shared (.unary .deref (.reg 1))
  | 5 => .unary .shared (.unary .deref (.reg 2))
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5,.reg 6]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end callReadyWired

namespace serveDirect
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .unary .shared (.unary .deref (.reg 9))
  | 5 => .unary .shared (.unary .deref (.reg 6))
  | 6 => .unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))
  | 7 => .unary .shared (.unary .deref (.reg 2))
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .field 0 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5,.reg 7,.reg 8]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end serveDirect

namespace serveBatch
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .ret 1
  | 5 => .unary .length (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 10 => .unary .shared (.unary .deref (.reg 15))
  | 11 => .unary .shared (.unary .deref (.reg 12))
  | 12 => .unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))
  | 13 => .unary .shared (.unary .deref (.reg 2))
  | 14 => .unary .shared (.unary .deref (.reg 3))
  | 15 => .field 0 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 5,.flag true]
  | 10 => [.reg 10,.reg 11,.reg 13,.reg 14]
  | _ => []
def observations : Nat → Term
  | 5 => .reg 4
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end serveBatch

namespace servePrefix
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .ret 1
  | 5 => .unary .length (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 10 => .unary .shared (.unary .deref (.reg 15))
  | 11 => .unary .shared (.unary .deref (.reg 12))
  | 12 => .unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))
  | 13 => .unary .shared (.unary .deref (.reg 2))
  | 14 => .unary .shared (.unary .deref (.reg 3))
  | 15 => .field 0 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 5,.flag false]
  | 10 => [.reg 10,.reg 11,.reg 13,.reg 14]
  | _ => []
def observations : Nat → Term
  | 5 => .reg 4
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end servePrefix

namespace serveWired
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .ret 1
  | 5 => .unary .length (.reg 6)
  | 6 => .unary .shared (.field 1 (.unary .deref (.reg 2)))
  | 10 => .unary .shared (.unary .deref (.reg 15))
  | 11 => .unary .shared (.unary .deref (.reg 12))
  | 12 => .unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))
  | 13 => .unary .shared (.unary .deref (.reg 2))
  | 14 => .unary .shared (.unary .deref (.reg 3))
  | 15 => .field 0 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 5,.flag false]
  | 10 => [.reg 10,.reg 11,.reg 13,.reg 14]
  | _ => []
def observations : Nat → Term
  | 5 => .reg 4
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end serveWired


end FormalProof4FHE.HasteBoots.HayateRustSource
