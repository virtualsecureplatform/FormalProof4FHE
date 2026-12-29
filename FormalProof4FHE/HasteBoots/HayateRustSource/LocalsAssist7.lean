module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist7
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace helper112
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => []
  | 24 => [.opaque,.opaque]
  | 38 => [.opaque]
  | 42 => [.opaque,.opaque]
  | 52 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper112

namespace helper113
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .unary .shared (.unary .deref (.reg 5))
  | 5 => .unary .shared (.reg 3)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4]
  | 4 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨4,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper113

namespace helper114
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .unary .shared (.unary .deref (.reg 5))
  | 5 => .unary .shared (.reg 3)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4]
  | 4 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨4,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper114

namespace tableWorker
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .reg 28
  | 14 => .unary .branch (.reg 15)
  | 15 => .ret 1
  | 16 => .unary .shared (.unary .deref (.reg 49))
  | 17 => .unary .shared (.unary .deref (.reg 50))
  | 18 => .unary .shared (.unary .deref (.reg 51))
  | 19 => .field 6 (.unary .deref (.reg 1))
  | 20 => .unary .shared (.unary .deref (.reg 2))
  | 21 => .reg 4
  | 28 => .unary .payload (.reg 14)
  | 29 => .ret 2
  | 31 => .reg 3
  | 32 => .unary .shared (.unary .deref (.reg 2))
  | 33 => .unary .shared (.unary .deref (.reg 34))
  | 34 => .unary .deref (.reg 35)
  | 35 => .unary .shared (.unary .deref (.reg 36))
  | 36 => .unary .shared (.reg 13)
  | 45 => .field 6 (.unary .deref (.reg 1))
  | 49 => .field 1 (.unary .deref (.reg 1))
  | 50 => .field 3 (.unary .deref (.reg 1))
  | 51 => .field 5 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.reg 16,.reg 17,.reg 18,.reg 19,.reg 20,.reg 21,.opaque]
  | 38 => [.opaque,.reg 31,.reg 32,.reg 33,.opaque]
  | 40 => []
  | 48 => []
  | _ => []
def observations : Nat → Term
  | 22 => .reg 29
  | 24 => .reg 45
  | _ => .opaque
def equations : Equations := ⟨8,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end tableWorker

namespace helper116
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => []
  | 24 => [.opaque,.opaque]
  | 38 => [.opaque]
  | 42 => [.opaque,.opaque]
  | 52 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper116

namespace helper117
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => []
  | 24 => [.opaque,.opaque]
  | 38 => [.opaque]
  | 42 => [.opaque,.opaque]
  | 52 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper117

namespace tableLeaves
def definitions : Nat → Term
  | 1 => .arg 0
  | 4 => .arg 3
  | 7 => .arg 6
  | 45 => .reg 4
  | 46 => .unary .shared (.unary .deref (.reg 1))
  | 51 => .unary .length (.reg 52)
  | 52 => .unary .shared (.unary .deref (.reg 7))
  | _ => .opaque
def arguments : Nat → List Term
  | 26 => []
  | 58 => []
  | 78 => []
  | 80 => [.reg 45,.reg 46,.opaque,.reg 51,.opaque]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end tableLeaves

namespace tableBlock
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .reg 1
  | 7 => .unary .shared (.unary .deref (.reg 2))
  | 8 => .reg 3
  | 9 => .unary .shared (.unary .deref (.reg 5))
  | 11 => .reg 4
  | 12 => .unary .shared (.unary .deref (.reg 2))
  | 13 => .reg 3
  | 14 => .unary .shared (.unary .deref (.reg 5))
  | _ => .opaque
def arguments : Nat → List Term
  | 2 => [.reg 7,.reg 8,.reg 9]
  | 8 => []
  | 10 => [.reg 12,.size 0,.reg 13,.reg 14]
  | 12 => [.opaque]
  | 22 => []
  | _ => []
def observations : Nat → Term
  | 3 => .reg 11
  | 13 => .reg 6
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end tableBlock


end FormalProof4FHE.HasteBoots.HayateRustSource
