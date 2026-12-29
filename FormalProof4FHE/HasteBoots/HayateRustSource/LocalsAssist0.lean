module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist0
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace profileHash
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 20 => []
  | 22 => []
  | 24 => [.opaque]
  | 36 => [.opaque,.opaque]
  | 40 => [.opaque,.opaque]
  | 44 => [.opaque]
  | 48 => [.opaque]
  | 58 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end profileHash

namespace trustedParent
def definitions : Nat → Term
  | 1 => .arg 0
  | 12 => .field 0 (.unary .deref (.reg 1))
  | 13 => .unary .shared (.unary .deref (.reg 14))
  | 14 => .unary .shared (.field 0 (.reg 15))
  | 15 => .ret 1
  | 16 => .unary .shared (.unary .deref (.reg 1))
  | 18 => .field 0 (.unary .deref (.reg 1))
  | 19 => .unary .shared (.unary .deref (.reg 20))
  | 20 => .unary .shared (.field 0 (.reg 21))
  | 21 => .ret 3
  | 22 => .unary .shared (.unary .deref (.reg 1))
  | 24 => .field 0 (.unary .deref (.reg 1))
  | 25 => .unary .shared (.unary .deref (.reg 26))
  | 26 => .unary .shared (.field 0 (.reg 27))
  | 27 => .ret 5
  | 28 => .unary .shared (.unary .deref (.reg 1))
  | 30 => .field 0 (.unary .deref (.reg 1))
  | 31 => .unary .shared (.unary .deref (.reg 32))
  | 32 => .unary .shared (.field 0 (.reg 33))
  | 33 => .ret 8
  | 34 => .unary .shared (.unary .deref (.reg 1))
  | 35 => .unary .shared (.unary .deref (.reg 36))
  | 36 => .unary .shared (.field 0 (.reg 37))
  | 37 => .ret 9
  | 38 => .unary .shared (.unary .deref (.reg 1))
  | 42 => .unary .slice (.reg 43)
  | 43 => .unary .shared (.unary .deref (.reg 44))
  | 44 => .reg 48
  | 45 => .unary .shared (.unary .deref (.reg 1))
  | 47 => .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]
  | 48 => .unary .shared (.reg 47)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => []
  | 22 => [.reg 16]
  | 28 => [.reg 13]
  | 30 => [.reg 22]
  | 40 => [.reg 19]
  | 42 => [.reg 28]
  | 46 => [.opaque,.reg 42,.reg 45]
  | 54 => [.reg 25]
  | 56 => [.reg 34]
  | 58 => [.reg 38]
  | 62 => []
  | 72 => [.reg 31]
  | 76 => [.reg 35]
  | _ => []
def observations : Nat → Term
  | 11 => .reg 12
  | 13 => .reg 18
  | 17 => .reg 24
  | 23 => .reg 30
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end trustedParent

namespace helper2
def definitions : Nat → Term
  | 2 => .arg 1
  | 183 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 40 => []
  | 96 => [.opaque]
  | 166 => [.opaque]
  | 272 => [.opaque,.reg 183]
  | 308 => [.opaque]
  | 330 => []
  | _ => []
def observations : Nat → Term
  | 11 => .named "algebra::extension::binomial_extension::impl::D#1"
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper2

namespace helper3
def definitions : Nat → Term
  | 1 => .arg 0
  | 6 => .unary .shared (.unary .deref (.reg 52))
  | 52 => .field 0 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 6]
  | 34 => []
  | 58 => [.opaque]
  | 60 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper3

namespace parentContexts
def definitions : Nat → Term
  | 0 => .unary .mapErr (.reg 2)
  | 1 => .arg 0
  | 2 => .ret 1
  | 3 => .unary .slice (.reg 4)
  | 4 => .unary .shared (.unary .deref (.reg 5))
  | 5 => .unary .shared (.reg 6)
  | 6 => .binary .prepend (.reg 7) (.binary .prepend (.reg 8) (.binary .prepend (.reg 9) (.binary .prepend (.reg 10) (.binary .prepend (.reg 11) (.binary .prepend (.reg 12) (.binary .prepend (.reg 13) (.binary .prepend (.reg 16) (.binary .prepend (.reg 19) (.binary .prepend (.reg 22) (.binary .prepend (.reg 25) (.binary .prepend (.reg 26) (.binary .prepend (.reg 27) (.binary .prepend (.reg 28) (.binary .prepend (.reg 29) (.binary .pair (.reg 30) (.reg 31))))))))))))))))
  | 7 => .unary .shared (.unary .deref (.reg 32))
  | 8 => .unary .shared (.unary .deref (.reg 33))
  | 9 => .unary .shared (.unary .deref (.reg 34))
  | 10 => .unary .shared (.unary .deref (.reg 35))
  | 11 => .unary .shared (.unary .deref (.reg 36))
  | 12 => .unary .shared (.unary .deref (.reg 37))
  | 13 => .unary .shared (.unary .deref (.reg 38))
  | 14 => .size 0
  | 16 => .unary .shared (.unary .deref (.reg 39))
  | 17 => .size 1
  | 19 => .unary .shared (.unary .deref (.reg 40))
  | 20 => .size 2
  | 22 => .unary .shared (.unary .deref (.reg 41))
  | 23 => .size 3
  | 25 => .unary .shared (.unary .deref (.reg 42))
  | 26 => .unary .shared (.unary .deref (.reg 43))
  | 27 => .unary .shared (.unary .deref (.reg 44))
  | 28 => .unary .shared (.unary .deref (.reg 45))
  | 29 => .unary .shared (.unary .deref (.reg 46))
  | 30 => .unary .shared (.unary .deref (.reg 47))
  | 31 => .unary .shared (.unary .deref (.reg 48))
  | 32 => .field 0 (.unary .deref (.reg 1))
  | 33 => .field 1 (.unary .deref (.reg 1))
  | 34 => .field 2 (.unary .deref (.reg 1))
  | 35 => .field 3 (.unary .deref (.reg 1))
  | 36 => .field 4 (.unary .deref (.reg 1))
  | 37 => .field 5 (.unary .deref (.reg 1))
  | 38 => .binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 14)
  | 39 => .binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 17)
  | 40 => .binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 20)
  | 41 => .binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 23)
  | 42 => .field 7 (.unary .deref (.reg 1))
  | 43 => .field 0 (.field 8 (.unary .deref (.reg 1)))
  | 44 => .field 1 (.field 8 (.unary .deref (.reg 1)))
  | 45 => .field 2 (.field 8 (.unary .deref (.reg 1)))
  | 46 => .field 3 (.field 8 (.unary .deref (.reg 1)))
  | 47 => .field 4 (.field 8 (.unary .deref (.reg 1)))
  | 48 => .field 5 (.field 8 (.unary .deref (.reg 1)))
  | _ => .opaque
def arguments : Nat → List Term
  | 16 => [.reg 3]
  | 24 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨7,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end parentContexts

namespace mainOracles
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 19)
  | 1 => .arg 0
  | 2 => .arg 1
  | 9 => .unary .shared (.unary .deref (.reg 1))
  | 19 => .ret 2
  | 20 => .unary .shared (.unary .deref (.reg 1))
  | 21 => .unary .shared (.unary .deref (.reg 22))
  | 22 => .unary .deref (.reg 23)
  | 23 => .unary .shared (.unary .deref (.reg 24))
  | 24 => .unary .shared (.field 0 (.unary .deref (.reg 2)))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 9]
  | 34 => [.unary .result (.reg 0)]
  | 42 => [.reg 20,.reg 21]
  | 46 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end mainOracles

namespace taus
def definitions : Nat → Term
  | 4 => .arg 3
  | 17 => .reg 4
  | 19 => .unary .slice (.reg 20)
  | 20 => .unary .shared (.unary .deref (.reg 21))
  | 21 => .reg 42
  | 24 => .unary .slice (.reg 25)
  | 25 => .unary .shared (.unary .deref (.reg 26))
  | 26 => .reg 44
  | 41 => .bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 42 => .unary .shared (.reg 41)
  | 43 => .bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 44 => .unary .shared (.reg 43)
  | _ => .opaque
def arguments : Nat → List Term
  | 28 => []
  | 30 => [.opaque,.reg 19,.opaque]
  | 32 => [.opaque,.reg 24,.opaque]
  | 50 => []
  | _ => []
def observations : Nat → Term
  | 13 => .reg 17
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end taus

namespace rotationLoop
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

end rotationLoop

namespace matrixContext
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 2)
  | 1 => .arg 0
  | 2 => .ret 1
  | 3 => .unary .shared (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 3]
  | 4 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end matrixContext

namespace helper9
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 5 => .unary .shared (.unary .deref (.reg 1))
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .unary .shared (.field 0 (.unary .deref (.reg 2)))
  | 15 => .unary .shared (.unary .deref (.reg 31))
  | 16 => .unary .shared (.unary .deref (.reg 2))
  | 24 => .unary .shared (.unary .deref (.reg 32))
  | 25 => .unary .shared (.unary .deref (.reg 2))
  | 31 => .field 0 (.unary .deref (.reg 1))
  | 32 => .field 2 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 5,.reg 6]
  | 16 => [.reg 15,.reg 16]
  | 26 => []
  | 40 => [.reg 24,.reg 25]
  | 42 => []
  | 60 => []
  | 62 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper9

namespace paramContexts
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

end paramContexts

namespace virtualBind
def definitions : Nat → Term
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 14 => .unary .shared (.unary .deref (.reg 5))
  | 121 => .unary .shared (.unary .deref (.reg 5))
  | 128 => .unary .slice (.reg 129)
  | 129 => .unary .shared (.unary .deref (.reg 130))
  | 130 => .reg 192
  | 142 => .unary .shared (.unary .deref (.reg 3))
  | 151 => .unary .shared (.unary .deref (.reg 4))
  | 191 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]
  | 192 => .unary .shared (.reg 191)
  | _ => .opaque
def arguments : Nat → List Term
  | 26 => []
  | 46 => []
  | 112 => []
  | 256 => [.reg 121]
  | 278 => [.reg 142]
  | 298 => [.reg 151]
  | 320 => [.opaque,.reg 128,.opaque]
  | 348 => []
  | _ => []
def observations : Nat → Term
  | 13 => .unary .length (.reg 14)
  | 95 => .named "algebra::extension::binomial_extension::impl::D#1"
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end virtualBind

namespace accBind
def definitions : Nat → Term
  | 0 => .unary .mapErr (.reg 116)
  | 5 => .arg 4
  | 19 => .field 0 (.binary .idx (.unary .deref (.reg 5)) (.reg 20))
  | 20 => .size 0
  | 79 => .unary .shared (.unary .deref (.reg 127))
  | 80 => .size 0
  | 94 => .unary .shared (.unary .deref (.reg 128))
  | 95 => .size 1
  | 106 => .unary .slice (.reg 107)
  | 107 => .unary .shared (.unary .deref (.reg 108))
  | 108 => .reg 145
  | 116 => .ret 4
  | 118 => .field 0 (.reg 119)
  | 119 => .unary .shared (.unary .deref (.reg 19))
  | 120 => .field 1 (.reg 121)
  | 121 => .unary .shared (.unary .deref (.reg 19))
  | 122 => .unary .slice (.reg 123)
  | 123 => .unary .shared (.unary .deref (.reg 124))
  | 124 => .reg 147
  | 127 => .field 0 (.binary .idx (.unary .deref (.reg 5)) (.reg 80))
  | 128 => .field 0 (.binary .idx (.unary .deref (.reg 5)) (.reg 95))
  | 144 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]
  | 145 => .unary .shared (.reg 144)
  | 146 => .bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]
  | 147 => .unary .shared (.reg 146)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => [.unary .result (.reg 0)]
  | 70 => [.unary .result (.reg 0)]
  | 150 => [.reg 79]
  | 170 => [.reg 94]
  | 196 => [.opaque,.reg 106,.opaque]
  | 208 => [.opaque,.reg 118,.reg 120,.reg 122]
  | 214 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end accBind

namespace helper13
def definitions : Nat → Term
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 9 => .unary .shared (.unary .deref (.reg 5))
  | 71 => .unary .shared (.unary .deref (.reg 121))
  | 81 => .unary .shared (.unary .deref (.reg 5))
  | 90 => .unary .shared (.unary .deref (.reg 6))
  | 97 => .unary .slice (.reg 98)
  | 98 => .unary .shared (.unary .deref (.reg 99))
  | 99 => .reg 146
  | 110 => .unary .shared (.unary .deref (.reg 3))
  | 121 => .field 0 (.unary .deref (.reg 4))
  | 145 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]
  | 146 => .unary .shared (.reg 145)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => []
  | 62 => []
  | 134 => [.reg 71]
  | 148 => [.reg 81]
  | 170 => [.reg 90]
  | 196 => [.reg 110]
  | 218 => [.opaque,.reg 97,.opaque]
  | 236 => []
  | _ => []
def observations : Nat → Term
  | 3 => .unary .length (.reg 9)
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper13

namespace rotationStep
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 137)
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .field 1 (.reg 2)
  | 5 => .field 2 (.reg 2)
  | 6 => .field 0 (.unary .deref (.reg 4))
  | 7 => .field 1 (.unary .deref (.reg 4))
  | 8 => .field 2 (.unary .deref (.reg 4))
  | 9 => .field 3 (.unary .deref (.reg 4))
  | 10 => .field 4 (.unary .deref (.reg 4))
  | 11 => .ret 3
  | 12 => .unary .shared (.unary .deref (.reg 13))
  | 13 => .binary .index (.reg 14) (.reg 15)
  | 14 => .unary .shared (.unary .deref (.reg 8))
  | 15 => .reg 3
  | 16 => .field 0 (.reg 18)
  | 17 => .field 1 (.reg 18)
  | 18 => .reg 27
  | 19 => .unary .branch (.reg 20)
  | 20 => .ret 4
  | 21 => .unary .shared (.unary .deref (.reg 7))
  | 22 => .unary .shared (.unary .deref (.reg 23))
  | 23 => .unary .shared (.reg 11)
  | 27 => .unary .payload (.reg 19)
  | 28 => .opaque
  | 37 => .binary .pair (.reg 38) (.reg 41)
  | 38 => .unary .shared (.unary .deref (.reg 141))
  | 39 => .size 0
  | 41 => .unary .shared (.unary .deref (.reg 42))
  | 42 => .unary .shared (.unary .deref (.reg 43))
  | 43 => .binary .index (.reg 44) (.reg 45)
  | 44 => .unary .shared (.field 2 (.unary .deref (.reg 5)))
  | 45 => .reg 3
  | 46 => .reg 87
  | 47 => .unary .branch (.reg 48)
  | 48 => .unary .mapErr (.reg 49)
  | 49 => .ret 1
  | 52 => .unary .shared (.unary .deref (.reg 9))
  | 53 => .unary .shared (.unary .deref (.reg 54))
  | 54 => .unary .deref (.reg 55)
  | 55 => .unary .shared (.unary .deref (.reg 56))
  | 56 => .unary .shared (.reg 17)
  | 57 => .unary .shared (.unary .deref (.reg 58))
  | 58 => .unary .deref (.reg 59)
  | 59 => .unary .shared (.unary .deref (.reg 60))
  | 60 => .unary .shared (.unary .deref (.reg 61))
  | 61 => .binary .index (.reg 62) (.reg 63)
  | 62 => .unary .shared (.field 3 (.unary .deref (.reg 5)))
  | 63 => .reg 3
  | 64 => .binary .pair (.reg 65) (.reg 68)
  | 65 => .binary .pair (.reg 66) (.reg 67)
  | 66 => .unary .shared (.unary .deref (.reg 143))
  | 67 => .unary .shared (.unary .deref (.reg 144))
  | 68 => .binary .pair (.reg 69) (.reg 74)
  | 69 => .unary .shared (.unary .deref (.reg 146))
  | 70 => .binary .index (.reg 71) (.reg 72)
  | 71 => .unary .shared (.reg 28)
  | 72 => .binary .mul (.size 2) (.reg 73)
  | 73 => .unary .deref (.reg 145)
  | 74 => .unary .shared (.unary .deref (.reg 148))
  | 75 => .binary .index (.reg 76) (.reg 77)
  | 76 => .unary .shared (.reg 28)
  | 77 => .binary .mul (.size 2) (.reg 78)
  | 78 => .unary .deref (.reg 147)
  | 79 => .unary .shared (.unary .deref (.reg 80))
  | 80 => .unary .shared (.unary .deref (.reg 81))
  | 81 => .binary .index (.reg 82) (.reg 83)
  | 82 => .unary .shared (.field 6 (.unary .deref (.reg 5)))
  | 83 => .reg 3
  | 87 => .unary .payload (.reg 47)
  | 108 => .reg 136
  | 109 => .unary .branch (.reg 110)
  | 110 => .unary .mapErr (.reg 111)
  | 111 => .ret 2
  | 114 => .unary .shared (.unary .deref (.reg 115))
  | 115 => .unary .shared (.reg 16)
  | 116 => .unary .shared (.unary .deref (.reg 153))
  | 127 => .reg 10
  | 128 => .unary .shared (.unary .deref (.reg 129))
  | 129 => .unary .shared (.unary .deref (.reg 130))
  | 130 => .binary .index (.reg 131) (.reg 132)
  | 131 => .unary .shared (.field 7 (.unary .deref (.reg 5)))
  | 132 => .reg 3
  | 136 => .unary .payload (.reg 109)
  | 137 => .binary .pair (.reg 138) (.reg 139)
  | 138 => .reg 46
  | 139 => .reg 108
  | 141 => .binary .idx (.field 6 (.unary .deref (.reg 6))) (.reg 39)
  | 143 => .field 0 (.reg 37)
  | 144 => .field 1 (.reg 37)
  | 145 => .field 1 (.opaque)
  | 146 => .field 0 (.unary .deref (.reg 70))
  | 147 => .field 1 (.opaque)
  | 148 => .field 1 (.unary .deref (.reg 75))
  | 153 => .field 7 (.unary .deref (.reg 6))
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 12]
  | 8 => [.reg 21,.reg 22]
  | 42 => [.unary .result (.reg 0)]
  | 66 => [.opaque,.reg 52,.reg 53,.reg 57,.unary .firstOracle (.field 0 (.field 0 (.reg 64))),.reg 79]
  | 128 => [.opaque,.reg 114,.reg 116,.opaque,.opaque,.opaque,.reg 127,.reg 128]
  | 160 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨11,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end rotationStep

namespace matrixPoint
def definitions : Nat → Term
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .reg 4
  | 14 => .reg 3
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.opaque,.reg 13,.reg 14]
  | 10 => []
  | 50 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end matrixPoint


end FormalProof4FHE.HasteBoots.HayateRustSource
