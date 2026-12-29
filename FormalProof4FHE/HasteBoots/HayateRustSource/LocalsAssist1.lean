module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist1
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace matrixDigest
def definitions : Nat → Term
  | 0 => .ret 3
  | _ => .opaque
def arguments : Nat → List Term
  | 16 => []
  | 26 => [.opaque,.opaque]
  | 30 => [.opaque]
  | 36 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨1,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end matrixDigest

namespace helper17
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 34 => []
  | 52 => []
  | 84 => [.opaque]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper17

namespace helper18
def definitions : Nat → Term
  | 0 => .unary .mapErr (.reg 3)
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .ret 1
  | 4 => .unary .shared (.unary .deref (.reg 1))
  | 5 => .unary .shared (.unary .deref (.reg 6))
  | 6 => .unary .shared (.field 1 (.unary .deref (.reg 2)))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5]
  | 8 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper18

namespace helper19
def definitions : Nat → Term
  | 0 => .unary .mapErr (.reg 3)
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .ret 1
  | 4 => .unary .shared (.unary .deref (.reg 1))
  | 5 => .unary .shared (.unary .deref (.reg 6))
  | 6 => .unary .shared (.field 2 (.unary .deref (.reg 2)))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5]
  | 8 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper19

namespace helper20
def definitions : Nat → Term
  | 3 => .arg 2
  | 4 => .arg 3
  | 19 => .unary .shared (.unary .deref (.reg 3))
  | 35 => .reg 4
  | 38 => .unary .slice (.reg 39)
  | 39 => .unary .shared (.unary .deref (.reg 40))
  | 40 => .reg 88
  | 87 => .bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]
  | 88 => .unary .shared (.reg 87)
  | _ => .opaque
def arguments : Nat → List Term
  | 28 => []
  | 42 => []
  | 72 => [.opaque,.reg 38,.opaque]
  | 92 => []
  | 108 => [.opaque,.bytes [72,97,115,116,101,66,111,111,116,115,32,119,104,105,114,32,99,97,110,111,110,105,99,97,108,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49],.opaque]
  | 110 => [.opaque]
  | 142 => []
  | _ => []
def observations : Nat → Term
  | 20 => .unary .length (.reg 19)
  | 36 => .reg 35
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper20

namespace helper21
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 22 => []
  | 24 => [.opaque]
  | 46 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper21

namespace helper22
def definitions : Nat → Term
  | 1 => .arg 0
  | 6 => .unary .shared (.unary .deref (.reg 39))
  | 39 => .field 0 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 6]
  | 32 => []
  | 42 => [.opaque]
  | 44 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper22

namespace inputBind
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 10 => .unary .shared (.unary .deref (.reg 2))
  | 11 => .unary .shared (.unary .deref (.reg 3))
  | 12 => .unary .shared (.unary .deref (.reg 4))
  | 13 => .unary .shared (.unary .deref (.reg 5))
  | 34 => .reg 51
  | 35 => .unary .branch (.reg 36)
  | 36 => .unary .mapErr (.reg 37)
  | 37 => .ret 2
  | 38 => .unary .slice (.reg 39)
  | 39 => .unary .shared (.unary .deref (.reg 40))
  | 40 => .unary .shared (.reg 41)
  | 41 => .binary .prepend (.reg 42) (.binary .prepend (.reg 43) (.binary .prepend (.reg 44) (.binary .prepend (.reg 45) (.binary .pair (.reg 46) (.reg 47)))))
  | 42 => .unary .shared (.unary .deref (.reg 67))
  | 43 => .unary .shared (.unary .deref (.reg 68))
  | 44 => .unary .shared (.unary .deref (.reg 69))
  | 45 => .unary .shared (.unary .deref (.reg 70))
  | 46 => .unary .shared (.unary .deref (.reg 71))
  | 47 => .unary .shared (.unary .deref (.reg 72))
  | 51 => .unary .payload (.reg 35)
  | 54 => .unary .slice (.reg 55)
  | 55 => .unary .shared (.unary .deref (.reg 56))
  | 56 => .reg 84
  | 57 => .unary .shared (.unary .deref (.reg 58))
  | 58 => .unary .shared (.reg 59)
  | 59 => .binary .prepend (.reg 60) (.binary .prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.binary .prepend (.reg 61) (.binary .prepend (.reg 62) (.binary .prepend (.reg 63) (.binary .pair (.reg 64) (.reg 65))))))
  | 60 => .reg 3
  | 61 => .reg 34
  | 62 => .reg 4
  | 63 => .reg 5
  | 64 => .reg 6
  | 65 => .reg 7
  | 67 => .field 0 (.unary .deref (.reg 2))
  | 68 => .field 1 (.unary .deref (.reg 2))
  | 69 => .field 2 (.unary .deref (.reg 2))
  | 70 => .field 3 (.unary .deref (.reg 2))
  | 71 => .field 4 (.unary .deref (.reg 2))
  | 72 => .field 5 (.unary .deref (.reg 2))
  | 83 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]
  | 84 => .unary .shared (.reg 83)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 10,.reg 11,.reg 12,.reg 13]
  | 26 => []
  | 48 => [.reg 38]
  | 50 => []
  | 68 => [.opaque,.reg 54,.reg 57]
  | 84 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨9,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end inputBind

namespace knownPoint
def definitions : Nat → Term
  | 0 => .unary .mapErr (.reg 27)
  | 2 => .arg 1
  | 6 => .unary .slice (.reg 7)
  | 7 => .unary .shared (.unary .deref (.reg 8))
  | 8 => .reg 41
  | 16 => .unary .shared (.unary .deref (.reg 2))
  | 27 => .ret 3
  | 29 => .field 0 (.reg 30)
  | 30 => .unary .shared (.unary .deref (.reg 2))
  | 31 => .field 1 (.reg 32)
  | 32 => .unary .shared (.unary .deref (.reg 2))
  | 33 => .unary .slice (.reg 34)
  | 34 => .unary .shared (.unary .deref (.reg 35))
  | 35 => .reg 43
  | 40 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]
  | 41 => .unary .shared (.reg 40)
  | 42 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]
  | 43 => .unary .shared (.reg 42)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 16]
  | 26 => [.unary .result (.reg 0)]
  | 28 => [.opaque,.reg 6,.opaque]
  | 46 => [.opaque,.reg 29,.reg 31,.reg 33]
  | 52 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end knownPoint

namespace switchOracles
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 18)
  | 1 => .arg 0
  | 2 => .arg 1
  | 9 => .unary .shared (.unary .deref (.reg 1))
  | 18 => .ret 2
  | 19 => .unary .shared (.unary .deref (.reg 1))
  | 20 => .unary .shared (.unary .deref (.reg 21))
  | 21 => .unary .deref (.reg 22)
  | 22 => .unary .shared (.unary .deref (.reg 23))
  | 23 => .unary .shared (.field 2 (.unary .deref (.reg 2)))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 9]
  | 34 => [.unary .result (.reg 0)]
  | 42 => [.reg 19,.reg 20]
  | 46 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end switchOracles

namespace stackDigest
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 38)
  | 1 => .arg 0
  | 6 => .unary .shared (.unary .deref (.reg 40))
  | 14 => .unary .slice (.reg 15)
  | 15 => .unary .shared (.unary .deref (.reg 16))
  | 16 => .reg 45
  | 38 => .ret 7
  | 40 => .field 0 (.unary .deref (.reg 1))
  | 44 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]
  | 45 => .unary .shared (.reg 44)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 6]
  | 18 => []
  | 26 => [.opaque,.reg 14]
  | 28 => [.unary .result (.reg 0)]
  | 36 => [.opaque,.opaque]
  | 40 => [.opaque,.opaque]
  | 44 => [.opaque,.opaque]
  | 46 => [.opaque]
  | 50 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end stackDigest

namespace slotDigests
def definitions : Nat → Term
  | 17 => .unary .slice (.reg 18)
  | 18 => .unary .shared (.unary .deref (.reg 19))
  | 19 => .reg 39
  | 38 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]
  | 39 => .unary .shared (.reg 38)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => []
  | 20 => []
  | 24 => [.opaque,.reg 17]
  | 32 => [.opaque,.opaque]
  | 36 => [.opaque,.opaque]
  | 38 => [.opaque]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end slotDigests

namespace helper28
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 93 => .unary .shared (.unary .deref (.reg 118))
  | 94 => .unary .shared (.unary .deref (.reg 2))
  | 103 => .unary .shared (.unary .deref (.reg 119))
  | 118 => .field 2 (.unary .deref (.reg 1))
  | 119 => .field 5 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 62 => []
  | 94 => [.opaque]
  | 170 => [.reg 93,.reg 94]
  | 188 => [.reg 103]
  | 204 => []
  | _ => []
def observations : Nat → Term
  | 17 => .named "algebra::extension::binomial_extension::impl::D#1"
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper28

namespace knownLoop
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.opaque,.opaque]
  | 10 => []
  | 38 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end knownLoop

namespace extractLoop
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.opaque,.opaque]
  | 10 => []
  | 38 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end extractLoop

namespace directPreflight
def definitions : Nat → Term
  | 0 => .ret 2
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | 8 => .unary .shared (.unary .deref (.reg 4))
  | 29 => .unary .slice (.reg 30)
  | 30 => .unary .shared (.unary .deref (.reg 31))
  | 31 => .reg 39
  | 32 => .unary .shared (.unary .deref (.reg 33))
  | 33 => .unary .shared (.reg 4)
  | 35 => .unary .shared (.unary .deref (.reg 2))
  | 36 => .unary .shared (.unary .deref (.reg 3))
  | 37 => .unary .shared (.unary .deref (.reg 4))
  | 38 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]
  | 39 => .unary .shared (.reg 38)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => [.unary .result (.reg 0)]
  | 46 => [.opaque,.reg 29,.reg 32]
  | 50 => [.unary .result (.reg 0)]
  | 54 => [.opaque,.reg 35,.reg 36,.reg 37]
  | 58 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 3 => .unary .length (.reg 6)
  | 8 => .unary .length (.reg 8)
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end directPreflight


end FormalProof4FHE.HasteBoots.HayateRustSource
