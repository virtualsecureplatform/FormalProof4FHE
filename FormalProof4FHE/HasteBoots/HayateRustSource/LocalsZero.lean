module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksZero
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace zero
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .unary .shared (.unary .deref (.reg 2))
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 5,.reg 6,.opaque]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end zero

namespace packedRounds
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .reg 13
  | 7 => .unary .branch (.reg 8)
  | 8 => .ret 1
  | 9 => .unary .shared (.unary .deref (.reg 2))
  | 13 => .unary .payload (.reg 7)
  | 14 => .ret 2
  | 15 => .field 0 (.unary .deref (.reg 2))
  | 16 => .reg 6
  | 17 => .unary .shared (.unary .deref (.reg 18))
  | 18 => .unary .deref (.reg 19)
  | 19 => .unary .shared (.unary .deref (.reg 20))
  | 20 => .unary .shared (.field 0 (.unary .deref (.reg 4)))
  | 27 => .unary .shared (.unary .deref (.reg 2))
  | 28 => .unary .shared (.unary .deref (.reg 3))
  | 34 => .field 1 (.unary .deref (.reg 2))
  | 37 => .unary .shared (.unary .deref (.reg 38))
  | 38 => .unary .deref (.reg 39)
  | 39 => .unary .shared (.unary .deref (.reg 40))
  | 40 => .unary .shared (.field 0 (.unary .deref (.reg 4)))
  | 41 => .reg 5
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 9]
  | 26 => [.reg 15,.reg 16,.reg 17]
  | 34 => [.opaque,.reg 27,.reg 28]
  | 60 => [.opaque,.reg 34,.opaque,.reg 37,.reg 41]
  | _ => []
def observations : Nat → Term
  | 16 => .reg 14
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end packedRounds

namespace packedVisits
def definitions : Nat → Term
  | 2 => .arg 1
  | 20 => .reg 2
  | 34 => .unary .slice (.reg 35)
  | 35 => .unary .shared (.unary .deref (.reg 36))
  | 36 => .reg 94
  | 40 => .unary .slice (.reg 41)
  | 41 => .unary .shared (.unary .deref (.reg 42))
  | 42 => .reg 96
  | 43 => .reg 2
  | 93 => .bytes [112,97,99,107,101,100,32,114,111,117,110,100]
  | 94 => .unary .shared (.reg 93)
  | 95 => .bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]
  | 96 => .unary .shared (.reg 95)
  | _ => .opaque
def arguments : Nat → List Term
  | 34 => [.reg 20,.opaque,.opaque]
  | 46 => [.opaque,.reg 34,.opaque]
  | 52 => [.opaque,.reg 40,.reg 43]
  | 68 => [.opaque,.opaque]
  | 78 => [.opaque]
  | 128 => []
  | 130 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end packedVisits

namespace round
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 6 => []
  | 22 => [.opaque,.opaque]
  | 34 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end round

namespace zeroRounds
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .reg 13
  | 6 => .unary .branch (.reg 7)
  | 7 => .ret 1
  | 9 => .unary .shared (.unary .deref (.reg 2))
  | 13 => .unary .payload (.reg 6)
  | 16 => .unary .shared (.unary .deref (.reg 2))
  | 17 => .reg 5
  | 18 => .unary .shared (.unary .deref (.reg 19))
  | 19 => .unary .deref (.reg 20)
  | 20 => .unary .shared (.unary .deref (.reg 21))
  | 21 => .unary .shared (.field 0 (.unary .deref (.reg 3)))
  | 26 => .ret 3
  | 28 => .unary .shared (.unary .deref (.reg 2))
  | 30 => .field 1 (.reg 32)
  | 31 => .field 2 (.reg 32)
  | 32 => .reg 44
  | 33 => .unary .branch (.reg 34)
  | 34 => .ret 4
  | 36 => .unary .shared (.unary .deref (.reg 2))
  | 37 => .unary .shared (.unary .deref (.reg 38))
  | 38 => .unary .deref (.reg 39)
  | 39 => .unary .shared (.unary .deref (.reg 40))
  | 40 => .unary .shared (.field 0 (.unary .deref (.reg 3)))
  | 44 => .unary .payload (.reg 33)
  | 56 => .reg 75
  | 57 => .unary .branch (.reg 58)
  | 58 => .ret 5
  | 64 => .unary .shared (.unary .deref (.reg 65))
  | 65 => .unary .deref (.reg 66)
  | 66 => .unary .shared (.unary .deref (.reg 67))
  | 67 => .unary .shared (.reg 31)
  | 68 => .unary .shared (.unary .deref (.reg 69))
  | 69 => .unary .shared (.field 1 (.unary .deref (.reg 3)))
  | 75 => .unary .payload (.reg 57)
  | 77 => .field 1 (.unary .deref (.reg 2))
  | 78 => .unary .shared (.unary .deref (.reg 79))
  | 79 => .unary .deref (.reg 80)
  | 80 => .unary .shared (.unary .deref (.reg 81))
  | 81 => .unary .shared (.reg 26)
  | 82 => .unary .shared (.unary .deref (.reg 83))
  | 83 => .unary .deref (.reg 84)
  | 84 => .unary .shared (.unary .deref (.reg 85))
  | 85 => .unary .shared (.reg 30)
  | 86 => .unary .shared (.unary .deref (.reg 87))
  | 87 => .unary .deref (.reg 88)
  | 88 => .unary .shared (.unary .deref (.reg 89))
  | 89 => .unary .shared (.field 0 (.reg 56))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 9]
  | 24 => [.reg 16,.reg 17,.reg 18]
  | 38 => [.opaque,.reg 28]
  | 50 => [.opaque,.reg 36,.reg 37]
  | 108 => [.opaque,.opaque,.reg 64,.reg 68,.opaque]
  | 154 => [.reg 77,.reg 78,.reg 82,.reg 86]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨9,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end zeroRounds

namespace checks
def definitions : Nat → Term
  | 3 => .arg 2
  | 19 => .unary .shared (.unary .deref (.reg 3))
  | 45 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 22 => []
  | 24 => [.opaque,.reg 19,.opaque]
  | 64 => []
  | 70 => [.opaque,.reg 45,.opaque]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end checks


end FormalProof4FHE.HasteBoots.HayateRustSource
