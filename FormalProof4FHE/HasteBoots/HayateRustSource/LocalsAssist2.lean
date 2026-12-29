module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist2
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace multChild
def definitions : Nat → Term
  | 2 => .arg 1
  | 5 => .unary .slice (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .reg 22
  | 8 => .unary .shared (.unary .deref (.reg 9))
  | 9 => .unary .shared (.reg 2)
  | 21 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115,32,118,49]
  | 22 => .unary .shared (.reg 21)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 5,.reg 8]
  | 24 => [.opaque,.opaque]
  | 32 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end multChild

namespace topProducts
def definitions : Nat → Term
  | 4 => .arg 3
  | 15 => .unary .slice (.reg 16)
  | 16 => .unary .shared (.unary .deref (.reg 17))
  | 17 => .reg 49
  | 37 => .unary .shared (.unary .deref (.reg 4))
  | 48 => .bytes [115,104,97,114,101,100,32,108,111,111,107,117,112,32,99,104,97,108,108,101,110,103,101,32,114,101,113,117,101,115,116]
  | 49 => .unary .shared (.reg 48)
  | _ => .opaque
def arguments : Nat → List Term
  | 20 => [.opaque,.reg 15,.opaque]
  | 22 => []
  | 32 => [.opaque,.opaque,.opaque,.opaque,.reg 37,.opaque]
  | 50 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end topProducts

namespace startProducts
def definitions : Nat → Term
  | 2 => .arg 1
  | 5 => .unary .slice (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .reg 28
  | 8 => .unary .shared (.unary .deref (.reg 9))
  | 9 => .unary .shared (.reg 2)
  | 12 => .unary .slice (.reg 13)
  | 13 => .unary .shared (.unary .deref (.reg 14))
  | 14 => .reg 30
  | 27 => .bytes [77,117,108,116,45,71,75,82,32,116,111,112,32,101,118,97,108,115,32,118,49]
  | 28 => .unary .shared (.reg 27)
  | 29 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | 30 => .unary .shared (.reg 29)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 5,.reg 8]
  | 4 => [.opaque,.reg 12]
  | 16 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end startProducts

namespace productLayers
def definitions : Nat → Term
  | 4 => .arg 3
  | 36 => .reg 4
  | _ => .opaque
def arguments : Nat → List Term
  | 26 => []
  | 32 => [.opaque,.opaque,.opaque,.opaque,.opaque,.reg 36]
  | 78 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end productLayers

namespace lookupFinish
def definitions : Nat → Term
  | 3 => .ret 1
  | 14 => .unary .slice (.reg 15)
  | 15 => .unary .shared (.unary .deref (.reg 16))
  | 16 => .reg 28
  | 22 => .unary .slice (.reg 23)
  | 23 => .unary .shared (.unary .deref (.reg 24))
  | 24 => .reg 30
  | 27 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,97,108,103,101,98,114,97,32,100,105,103,101,115,116]
  | 28 => .unary .shared (.reg 27)
  | 29 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,97,108,103,101,98,114,97,32,116,114,97,110,115,99,114,105,112,116]
  | 30 => .unary .shared (.reg 29)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque]
  | 6 => [.opaque,.opaque]
  | 8 => [.opaque,.reg 14,.opaque]
  | 16 => [.opaque,.reg 22,.opaque]
  | 20 => []
  | 24 => []
  | _ => []
def observations : Nat → Term
  | 3 => .reg 3
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end lookupFinish

namespace directUsed
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 34 => []
  | 36 => [.opaque]
  | 48 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end directUsed

namespace helper38
def definitions : Nat → Term
  | 2 => .arg 1
  | 12 => .field 0 (.unary .deref (.reg 2))
  | 28 => .unary .slice (.reg 29)
  | 29 => .unary .shared (.unary .deref (.reg 30))
  | 30 => .reg 40
  | 31 => .unary .shared (.unary .deref (.reg 2))
  | 39 => .bytes [112,97,99,107,101,100,32,122,101,114,111,99,104,101,99,107,32,118,49]
  | 40 => .unary .shared (.reg 39)
  | _ => .opaque
def arguments : Nat → List Term
  | 36 => []
  | 56 => [.opaque,.reg 28,.reg 31]
  | 62 => []
  | _ => []
def observations : Nat → Term
  | 9 => .reg 12
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper38

namespace helper39
def definitions : Nat → Term
  | 15 => .unary .slice (.reg 16)
  | 16 => .unary .shared (.unary .deref (.reg 17))
  | 17 => .reg 45
  | 39 => .unary .slice (.reg 40)
  | 40 => .unary .shared (.unary .deref (.reg 41))
  | 41 => .reg 47
  | 44 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,101,113,117,97,108,105,116,121,32,118,52]
  | 45 => .unary .shared (.reg 44)
  | 46 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,105,110,100,101,112,101,110,100,101,110,116,32,101,113,117,97,108,105,116,121]
  | 47 => .unary .shared (.reg 46)
  | _ => .opaque
def arguments : Nat → List Term
  | 20 => [.opaque,.reg 15,.opaque]
  | 46 => []
  | 48 => [.opaque,.reg 39,.opaque]
  | 52 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper39

namespace helper40
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .field 1 (.unary .deref (.reg 2))
  | 7 => .unary .slice (.reg 8)
  | 8 => .unary .shared (.unary .deref (.reg 9))
  | 9 => .reg 49
  | 10 => .unary .shared (.unary .deref (.reg 11))
  | 11 => .unary .shared (.reg 3)
  | 16 => .reg 4
  | 48 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,109,101,115,115,97,103,101]
  | 49 => .unary .shared (.reg 48)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 7,.reg 10]
  | 4 => [.opaque,.reg 16,.flag false]
  | 56 => []
  | 58 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper40

namespace beginDeferred
def definitions : Nat → Term
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 10 => .unary .slice (.reg 11)
  | 11 => .unary .shared (.unary .deref (.reg 12))
  | 12 => .reg 58
  | 13 => .unary .shared (.unary .deref (.reg 14))
  | 14 => .unary .shared (.reg 15)
  | 15 => .binary .prepend (.reg 16) (.binary .prepend (.reg 17) (.binary .prepend (.reg 18) (.binary .pair (.reg 19) (.reg 20))))
  | 16 => .reg 7
  | 17 => .reg 3
  | 18 => .reg 4
  | 19 => .reg 5
  | 20 => .reg 6
  | 21 => .ret 2
  | 25 => .unary .slice (.reg 26)
  | 26 => .unary .shared (.unary .deref (.reg 27))
  | 27 => .reg 60
  | 28 => .unary .slice (.reg 29)
  | 29 => .unary .shared (.unary .deref (.reg 30))
  | 30 => .reg 62
  | 36 => .unary .slice (.reg 37)
  | 37 => .unary .shared (.unary .deref (.reg 38))
  | 38 => .reg 64
  | 45 => .unary .slice (.reg 46)
  | 46 => .unary .shared (.unary .deref (.reg 47))
  | 47 => .reg 66
  | 57 => .bytes [72,97,115,116,101,66,111,111,116,115,32,100,101,102,101,114,114,101,100,32,109,117,108,116,105,45,115,116,97,103,101,32,87,72,73,82,32,99,108,97,105,109,115,32,118,49]
  | 58 => .unary .shared (.reg 57)
  | 59 => .bytes [99,108,97,115,115,105,99,97,108,32,100,101,102,101,114,114,101,100,32,109,117,108,116,105,45,115,116,97,103,101,32,87,72,73,82,32,99,104,105,108,100,32,118,49]
  | 60 => .unary .shared (.reg 59)
  | 61 => .bytes [100,101,102,101,114,114,101,100,32,109,117,108,116,105,45,115,116,97,103,101,32,87,72,73,82,32,80,67,83]
  | 62 => .unary .shared (.reg 61)
  | 63 => .bytes [100,101,102,101,114,114,101,100,32,109,117,108,116,105,45,115,116,97,103,101,32,87,72,73,82,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 64 => .unary .shared (.reg 63)
  | 65 => .bytes [100,101,102,101,114,114,101,100,32,109,117,108,116,105,45,115,116,97,103,101,32,87,72,73,82,32,99,104,105,108,100,32,118,49]
  | 66 => .unary .shared (.reg 65)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 10,.reg 13]
  | 4 => [.opaque]
  | 10 => [.opaque,.reg 25,.reg 28]
  | 12 => [.opaque,.reg 36,.opaque]
  | 20 => []
  | 24 => []
  | 28 => [.opaque,.reg 45,.opaque]
  | 32 => []
  | _ => []
def observations : Nat → Term
  | 5 => .reg 21
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end beginDeferred

namespace plainGamma
def definitions : Nat → Term
  | 0 => .ret 2
  | 2 => .arg 1
  | 3 => .ret 3
  | 4 => .unary .shared (.unary .deref (.reg 2))
  | 5 => .unary .discriminant (.reg 3)
  | 6 => .field 0 (.reg 3)
  | 9 => .unary .slice (.reg 10)
  | 10 => .unary .shared (.unary .deref (.reg 11))
  | 11 => .reg 22
  | 12 => .unary .shared (.unary .deref (.reg 13))
  | 13 => .unary .shared (.reg 6)
  | 15 => .unary .slice (.reg 16)
  | 16 => .unary .shared (.unary .deref (.reg 17))
  | 17 => .reg 24
  | 21 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,115,116,97,103,101,32,118,105,114,116,117,97,108,32,78,84,84,32,118,49]
  | 22 => .unary .shared (.reg 21)
  | 23 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,98,97,116,99,104,32,103,97,109,109,97,32,118,49]
  | 24 => .unary .shared (.reg 23)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4]
  | 6 => [.opaque,.reg 9,.reg 12]
  | 22 => [.opaque,.reg 15]
  | 30 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 3 => .reg 5
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end plainGamma

namespace liftGamma
def definitions : Nat → Term
  | 0 => .ret 4
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .reg 3
  | 9 => .unary .slice (.reg 10)
  | 10 => .unary .shared (.unary .deref (.reg 11))
  | 11 => .reg 40
  | 12 => .unary .shared (.unary .deref (.reg 13))
  | 13 => .unary .shared (.reg 4)
  | 14 => .ret 5
  | 15 => .unary .shared (.unary .deref (.reg 2))
  | 16 => .unary .discriminant (.reg 14)
  | 17 => .field 0 (.reg 14)
  | 20 => .unary .slice (.reg 21)
  | 21 => .unary .shared (.unary .deref (.reg 22))
  | 22 => .reg 42
  | 23 => .unary .shared (.unary .deref (.reg 24))
  | 24 => .unary .shared (.reg 17)
  | 27 => .unary .slice (.reg 28)
  | 28 => .unary .shared (.unary .deref (.reg 29))
  | 29 => .reg 44
  | 30 => .unary .shared (.unary .deref (.reg 31))
  | 31 => .unary .shared (.reg 5)
  | 33 => .unary .slice (.reg 34)
  | 34 => .unary .shared (.unary .deref (.reg 35))
  | 35 => .reg 46
  | 39 => .bytes [76,105,102,116,87,72,73,82,32,100,101,102,101,114,114,101,100,32,114,111,119,32,108,97,121,111,117,116,115,32,118,49]
  | 40 => .unary .shared (.reg 39)
  | 41 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,115,116,97,103,101,32,118,105,114,116,117,97,108,32,78,84,84,32,118,49]
  | 42 => .unary .shared (.reg 41)
  | 43 => .bytes [76,105,102,116,87,72,73,82,32,100,101,102,101,114,114,101,100,32,114,111,119,32,101,118,97,108,115,32,118,49]
  | 44 => .unary .shared (.reg 43)
  | 45 => .bytes [87,72,73,82,32,100,101,102,101,114,114,101,100,32,98,97,116,99,104,32,103,97,109,109,97,32,118,49]
  | 46 => .unary .shared (.reg 45)
  | _ => .opaque
def arguments : Nat → List Term
  | 2 => [.opaque,.reg 9,.reg 12]
  | 8 => [.reg 15]
  | 14 => [.opaque,.reg 20,.reg 23]
  | 30 => [.opaque,.reg 27,.reg 30]
  | 38 => [.opaque,.reg 33]
  | 42 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 7 => .reg 16
  | 23 => .reg 6
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end liftGamma

namespace helper44
def definitions : Nat → Term
  | 2 => .arg 1
  | 4 => .arg 3
  | 10 => .arg 9
  | 33 => .unary .slice (.reg 34)
  | 34 => .unary .shared (.unary .deref (.reg 35))
  | 35 => .reg 244
  | 49 => .unary .slice (.reg 50)
  | 50 => .unary .shared (.unary .deref (.reg 51))
  | 51 => .reg 246
  | 61 => .unary .slice (.reg 62)
  | 62 => .unary .shared (.unary .deref (.reg 63))
  | 63 => .reg 248
  | 74 => .unary .shared (.unary .deref (.reg 75))
  | 75 => .unary .deref (.reg 76)
  | 76 => .unary .shared (.unary .deref (.reg 77))
  | 77 => .unary .shared (.field 3 (.unary .deref (.reg 10)))
  | 156 => .unary .slice (.reg 157)
  | 157 => .unary .shared (.unary .deref (.reg 158))
  | 158 => .reg 250
  | 159 => .unary .shared (.unary .deref (.reg 160))
  | 160 => .unary .shared (.field 4 (.unary .deref (.reg 10)))
  | 163 => .unary .slice (.reg 164)
  | 164 => .unary .shared (.unary .deref (.reg 165))
  | 165 => .reg 252
  | 210 => .unary .shared (.unary .deref (.reg 211))
  | 211 => .unary .shared (.field 5 (.unary .deref (.reg 10)))
  | 218 => .unary .shared (.unary .deref (.reg 2))
  | 220 => .unary .shared (.unary .deref (.reg 4))
  | 221 => .unary .shared (.unary .deref (.reg 222))
  | 222 => .unary .deref (.reg 223)
  | 223 => .unary .shared (.unary .deref (.reg 224))
  | 224 => .unary .shared (.field 6 (.unary .deref (.reg 10)))
  | 225 => .unary .shared (.unary .deref (.reg 226))
  | 226 => .unary .shared (.field 7 (.unary .deref (.reg 10)))
  | 243 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,114,111,119,32,118,49]
  | 244 => .unary .shared (.reg 243)
  | 245 => .bytes [76,105,102,116,87,72,73,82,32,90,75,32,66,97,116,99,104,70,111,108,100,32,109,97,115,107,32,99,111,109,109,105,116,32,118,49]
  | 246 => .unary .shared (.reg 245)
  | 247 => .bytes [76,105,102,116,87,72,73,82,32,90,75,32,66,97,116,99,104,70,111,108,100,32,109,97,115,107,32,97,108,112,104,97,32,118,49]
  | 248 => .unary .shared (.reg 247)
  | 249 => .bytes [76,105,102,116,87,72,73,82,32,90,75,32,66,97,116,99,104,70,111,108,100,32,109,97,115,107,32,101,118,97,108,32,118,49]
  | 250 => .unary .shared (.reg 249)
  | 251 => .bytes [76,105,102,116,87,72,73,82,32,90,75,32,66,97,116,99,104,70,111,108,100,32,109,97,115,107,32,111,112,101,110,32,103,97,109,109,97,32,118,49]
  | 252 => .unary .shared (.reg 251)
  | _ => .opaque
def arguments : Nat → List Term
  | 16 => []
  | 44 => [.opaque,.reg 33]
  | 56 => [.opaque,.reg 49,.opaque]
  | 62 => [.opaque,.reg 61]
  | 70 => [.opaque,.opaque,.reg 74]
  | 112 => [.opaque,.reg 156,.reg 159]
  | 118 => [.opaque,.reg 163]
  | 218 => [.opaque,.opaque,.opaque,.opaque,.opaque,.reg 210,.opaque]
  | 240 => [.reg 218,.opaque,.reg 220,.reg 221,.reg 225,.opaque]
  | 252 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper44

namespace helper45
def definitions : Nat → Term
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 8 => .unary .shared (.unary .deref (.reg 1))
  | 10 => .unary .shared (.unary .deref (.reg 3))
  | 11 => .unary .shared (.unary .deref (.reg 4))
  | 12 => .unary .shared (.unary .deref (.reg 5))
  | 14 => .reg 6
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 8,.opaque,.reg 10,.reg 11,.reg 12,.flag true,.opaque,.reg 14]
  | 6 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper45

namespace stackedPreflight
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

end stackedPreflight

namespace stackedUsed
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 34 => []
  | 36 => [.opaque]
  | 48 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end stackedUsed


end FormalProof4FHE.HasteBoots.HayateRustSource
