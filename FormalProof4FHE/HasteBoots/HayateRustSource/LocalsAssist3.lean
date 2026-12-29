module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist3
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace knownStep
def definitions : Nat → Term
  | 0 => .ret 1
  | 2 => .arg 1
  | 4 => .field 1 (.reg 2)
  | 7 => .unary .shared (.unary .deref (.reg 4))
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.opaque,.reg 7,.opaque]
  | 8 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end knownStep

namespace extractStep
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 76)
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .field 1 (.reg 2)
  | 5 => .field 2 (.reg 2)
  | 6 => .unary .shared (.field 0 (.unary .deref (.reg 4)))
  | 7 => .unary .shared (.field 1 (.unary .deref (.reg 4)))
  | 8 => .unary .shared (.field 2 (.unary .deref (.reg 4)))
  | 9 => .reg 23
  | 10 => .unary .branch (.reg 11)
  | 11 => .unary .mapErr (.reg 12)
  | 12 => .ret 1
  | 14 => .unary .shared (.unary .deref (.reg 6))
  | 15 => .unary .shared (.unary .deref (.reg 16))
  | 16 => .unary .shared (.field 0 (.unary .deref (.reg 17)))
  | 17 => .binary .index (.reg 18) (.reg 19)
  | 18 => .unary .shared (.unary .deref (.reg 5))
  | 19 => .reg 3
  | 23 => .unary .payload (.reg 10)
  | 24 => .reg 62
  | 25 => .unary .branch (.reg 26)
  | 26 => .ret 3
  | 27 => .unary .shared (.unary .deref (.reg 78))
  | 28 => .field 1 (.unary .deref (.reg 6))
  | 29 => .field 0 (.unary .deref (.reg 6))
  | 30 => .unary .shared (.unary .deref (.reg 31))
  | 31 => .unary .deref (.reg 32)
  | 32 => .unary .shared (.unary .deref (.reg 33))
  | 33 => .unary .shared (.unary .deref (.reg 34))
  | 34 => .binary .index (.reg 35) (.reg 36)
  | 35 => .unary .shared (.field 0 (.unary .deref (.reg 79)))
  | 36 => .reg 3
  | 37 => .unary .shared (.unary .deref (.reg 38))
  | 38 => .unary .deref (.reg 39)
  | 39 => .unary .shared (.unary .deref (.reg 40))
  | 40 => .unary .shared (.unary .deref (.reg 41))
  | 41 => .binary .index (.reg 42) (.reg 43)
  | 42 => .unary .shared (.field 1 (.unary .deref (.reg 80)))
  | 43 => .reg 3
  | 44 => .unary .deref (.reg 45)
  | 45 => .binary .index (.reg 46) (.reg 47)
  | 46 => .unary .shared (.field 2 (.unary .deref (.reg 81)))
  | 47 => .reg 3
  | 48 => .unary .shared (.unary .deref (.reg 49))
  | 49 => .unary .deref (.reg 50)
  | 50 => .unary .shared (.unary .deref (.reg 51))
  | 51 => .unary .shared (.field 0 (.reg 9))
  | 52 => .unary .shared (.unary .deref (.reg 53))
  | 53 => .unary .deref (.reg 54)
  | 54 => .unary .shared (.unary .deref (.reg 55))
  | 55 => .unary .shared (.field 1 (.unary .deref (.reg 56)))
  | 56 => .binary .index (.reg 57) (.reg 58)
  | 57 => .unary .shared (.unary .deref (.reg 5))
  | 58 => .reg 3
  | 62 => .unary .payload (.reg 25)
  | 66 => .unary .shared (.reg 9)
  | 67 => .unary .shared (.unary .deref (.reg 6))
  | 68 => .unary .shared (.unary .deref (.reg 69))
  | 69 => .unary .deref (.reg 70)
  | 70 => .unary .shared (.unary .deref (.reg 71))
  | 71 => .unary .shared (.reg 24)
  | 76 => .field 0 (.reg 9)
  | 78 => .unary .deref (.reg 7)
  | 79 => .unary .deref (.reg 8)
  | 80 => .unary .deref (.reg 8)
  | 81 => .unary .deref (.reg 8)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.opaque,.reg 14,.reg 15]
  | 40 => [.unary .result (.reg 0)]
  | 60 => [.reg 27,.reg 28,.reg 29,.reg 30,.reg 37,.reg 44,.reg 48,.reg 52]
  | 78 => [.reg 66,.reg 67,.reg 68]
  | 110 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨10,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end extractStep

namespace directIssue
def definitions : Nat → Term
  | 2 => .arg 1
  | 30 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => []
  | 30 => [.opaque,.opaque,.reg 30,.opaque]
  | 72 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end directIssue

namespace lookupChild
def definitions : Nat → Term
  | 2 => .arg 1
  | 5 => .unary .slice (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .reg 42
  | 8 => .unary .shared (.unary .deref (.reg 9))
  | 9 => .unary .shared (.reg 2)
  | 10 => .ret 2
  | 14 => .unary .slice (.reg 15)
  | 15 => .unary .shared (.unary .deref (.reg 16))
  | 16 => .reg 44
  | 17 => .unary .slice (.reg 18)
  | 18 => .unary .shared (.unary .deref (.reg 19))
  | 19 => .reg 46
  | 25 => .unary .slice (.reg 26)
  | 26 => .unary .shared (.unary .deref (.reg 27))
  | 27 => .reg 48
  | 34 => .unary .slice (.reg 35)
  | 35 => .unary .shared (.unary .deref (.reg 36))
  | 36 => .reg 50
  | 41 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]
  | 42 => .unary .shared (.reg 41)
  | 43 => .bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]
  | 44 => .unary .shared (.reg 43)
  | 45 => .bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]
  | 46 => .unary .shared (.reg 45)
  | 47 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 48 => .unary .shared (.reg 47)
  | 49 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]
  | 50 => .unary .shared (.reg 49)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 5,.reg 8]
  | 4 => [.opaque]
  | 10 => [.opaque,.reg 14,.reg 17]
  | 12 => [.opaque,.reg 25,.opaque]
  | 20 => []
  | 24 => []
  | 32 => [.opaque,.reg 34,.opaque]
  | 36 => []
  | _ => []
def observations : Nat → Term
  | 5 => .reg 10
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end lookupChild

namespace repeatProducts
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 14 => []
  | 18 => [.opaque,.opaque,.opaque]
  | 56 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end repeatProducts

namespace productLayer
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 6 => .arg 5
  | 7 => .binary .add (.reg 8) (.size 1)
  | 8 => .reg 2
  | 25 => .unary .slice (.reg 26)
  | 26 => .unary .shared (.unary .deref (.reg 27))
  | 27 => .reg 125
  | 33 => .unary .discriminant (.reg 6)
  | 50 => .reg 7
  | 51 => .unary .shared (.unary .deref (.reg 52))
  | 52 => .unary .deref (.reg 53)
  | 53 => .unary .shared (.unary .deref (.reg 54))
  | 54 => .unary .shared (.field 0 (.unary .deref (.reg 3)))
  | 76 => .unary .discriminant (.reg 6)
  | 93 => .unary .slice (.reg 94)
  | 94 => .unary .shared (.unary .deref (.reg 95))
  | 95 => .reg 127
  | 104 => .unary .slice (.reg 105)
  | 105 => .unary .shared (.unary .deref (.reg 106))
  | 106 => .reg 129
  | 124 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]
  | 125 => .unary .shared (.reg 124)
  | 126 => .bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]
  | 127 => .unary .shared (.reg 126)
  | 128 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | 129 => .unary .shared (.reg 128)
  | _ => .opaque
def arguments : Nat → List Term
  | 16 => []
  | 32 => [.opaque,.reg 25]
  | 56 => [.opaque,.reg 50,.reg 51,.opaque]
  | 112 => [.opaque,.reg 93,.opaque]
  | 116 => [.opaque,.reg 104]
  | 132 => []
  | _ => []
def observations : Nat → Term
  | 21 => .reg 33
  | 49 => .reg 76
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end productLayer

namespace helper54
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 19 => .reg 3
  | 21 => .unary .slice (.reg 22)
  | 22 => .unary .shared (.unary .deref (.reg 23))
  | 23 => .reg 81
  | 26 => .unary .slice (.reg 27)
  | 27 => .unary .shared (.unary .deref (.reg 28))
  | 28 => .reg 83
  | 43 => .reg 3
  | 46 => .unary .slice (.reg 47)
  | 47 => .unary .shared (.unary .deref (.reg 48))
  | 48 => .reg 73
  | 49 => .binary .mul (.reg 50) (.reg 51)
  | 50 => .reg 2
  | 51 => .reg 2
  | 54 => .unary .slice (.reg 55)
  | 55 => .unary .shared (.unary .deref (.reg 56))
  | 56 => .reg 77
  | 57 => .reg 2
  | 60 => .unary .slice (.reg 61)
  | 61 => .unary .shared (.unary .deref (.reg 62))
  | 62 => .reg 75
  | 63 => .binary .mul (.reg 64) (.reg 65)
  | 64 => .reg 2
  | 65 => .reg 2
  | 68 => .unary .slice (.reg 69)
  | 69 => .unary .shared (.unary .deref (.reg 70))
  | 70 => .reg 79
  | 71 => .reg 2
  | 72 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 73 => .unary .shared (.reg 72)
  | 74 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 75 => .unary .shared (.reg 74)
  | 76 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 77 => .unary .shared (.reg 76)
  | 78 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 79 => .unary .shared (.reg 78)
  | 80 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 81 => .unary .shared (.reg 80)
  | 82 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 83 => .unary .shared (.reg 82)
  | _ => .opaque
def arguments : Nat → List Term
  | 14 => [.opaque,.reg 46,.reg 49]
  | 16 => [.opaque,.reg 60,.reg 63]
  | 24 => [.opaque,.reg 54,.reg 57]
  | 28 => [.opaque,.reg 68,.reg 71]
  | 50 => []
  | 54 => [.opaque,.reg 21,.opaque]
  | 56 => [.opaque,.reg 26,.opaque]
  | 84 => []
  | _ => []
def observations : Nat → Term
  | 5 => .reg 43
  | 23 => .reg 19
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper54

namespace helper55
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 13 => .unary .slice (.reg 14)
  | 14 => .unary .shared (.unary .deref (.reg 15))
  | 15 => .reg 26
  | 16 => .unary .shared (.unary .deref (.reg 2))
  | 19 => .unary .slice (.reg 20)
  | 20 => .unary .shared (.unary .deref (.reg 21))
  | 21 => .reg 28
  | 22 => .unary .shared (.unary .deref (.reg 23))
  | 23 => .unary .shared (.reg 3)
  | 25 => .bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]
  | 26 => .unary .shared (.reg 25)
  | 27 => .bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]
  | 28 => .unary .shared (.reg 27)
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.opaque,.reg 13,.reg 16]
  | 12 => []
  | 16 => [.opaque,.reg 19,.reg 22]
  | 20 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper55

namespace variablePoint
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 26 => []
  | 28 => [.opaque,.opaque,.opaque,.opaque]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end variablePoint

namespace stageWeights
def definitions : Nat → Term
  | 1 => .arg 0
  | 9 => .field 1 (.unary .deref (.reg 1))
  | 11 => .field 2 (.unary .deref (.reg 1))
  | 12 => .field 6 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 54 => []
  | 64 => [.opaque,.opaque,.size 3]
  | 110 => []
  | 116 => [.opaque,.opaque,.size 10]
  | 178 => []
  | _ => []
def observations : Nat → Term
  | 2 => .reg 11
  | 4 => .reg 12
  | 105 => .reg 9
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end stageWeights

namespace helper58
def definitions : Nat → Term
  | 1 => .arg 0
  | 6 => .arg 5
  | 38 => .unary .slice (.reg 39)
  | 39 => .unary .shared (.unary .deref (.reg 40))
  | 40 => .reg 72
  | 45 => .unary .shared (.unary .deref (.reg 1))
  | 51 => .unary .shared (.unary .deref (.reg 1))
  | 64 => .unary .shared (.unary .deref (.reg 65))
  | 65 => .unary .shared (.field 1 (.unary .deref (.reg 6)))
  | 71 => .bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]
  | 72 => .unary .shared (.reg 71)
  | _ => .opaque
def arguments : Nat → List Term
  | 26 => [.reg 45]
  | 28 => [.opaque,.reg 38,.opaque]
  | 32 => [.reg 51,.opaque,.opaque,.opaque,.reg 64,.opaque]
  | 36 => []
  | 38 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper58

namespace helper59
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
  | 0 => [.reg 8,.opaque,.reg 10,.reg 11,.reg 12,.opaque,.reg 14]
  | 6 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper59

namespace stackedIssue
def definitions : Nat → Term
  | 2 => .arg 1
  | 30 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => []
  | 30 => [.opaque,.opaque,.reg 30,.opaque]
  | 72 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end stackedIssue

namespace directBind
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 114)
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .field 0 (.binary .idx (.unary .deref (.reg 4)) (.reg 14))
  | 14 => .size 0
  | 17 => .field 1 (.reg 18)
  | 18 => .unary .shared (.unary .deref (.reg 13))
  | 27 => .reg 40
  | 28 => .unary .branch (.reg 29)
  | 29 => .unary .orElse (.reg 30)
  | 30 => .binary .checkedAdd (.reg 31) (.reg 33)
  | 31 => .field 0 (.reg 32)
  | 32 => .unary .shared (.unary .deref (.reg 13))
  | 33 => .unary .widen (.reg 34)
  | 34 => .unary .logTwo (.reg 35)
  | 35 => .reg 17
  | 40 => .unary .payload (.reg 28)
  | 60 => .reg 27
  | 86 => .reg 94
  | 87 => .unary .branch (.reg 88)
  | 88 => .unary .mapErr (.reg 89)
  | 89 => .ret 1
  | 90 => .unary .shared (.unary .deref (.reg 4))
  | 94 => .unary .payload (.reg 87)
  | 97 => .unary .slice (.reg 98)
  | 98 => .unary .shared (.unary .deref (.reg 99))
  | 99 => .reg 136
  | 100 => .unary .shared (.unary .deref (.reg 101))
  | 101 => .unary .shared (.reg 102)
  | 102 => .binary .prepend (.reg 103) (.binary .prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.binary .pair (.reg 104) (.reg 113)))
  | 103 => .reg 2
  | 104 => .reg 112
  | 105 => .unary .branch (.reg 106)
  | 106 => .unary .mapErr (.reg 107)
  | 107 => .ret 2
  | 108 => .unary .shared (.unary .deref (.reg 3))
  | 112 => .unary .payload (.reg 105)
  | 113 => .reg 86
  | 114 => .binary .pair (.reg 115) (.reg 116)
  | 115 => .reg 27
  | 116 => .reg 17
  | 135 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | 136 => .unary .shared (.reg 135)
  | _ => .opaque
def arguments : Nat → List Term
  | 16 => [.unary .result (.reg 0)]
  | 38 => [.unary .result (.reg 0)]
  | 180 => [.reg 90]
  | 194 => [.reg 108]
  | 216 => [.opaque,.reg 97,.reg 100]
  | 234 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 13 => .named "algebra::extension::binomial_extension::impl::D#1"
  | 63 => .reg 60
  | _ => .opaque
def equations : Equations := ⟨15,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end directBind

namespace tupleDraw
def definitions : Nat → Term
  | 6 => .unary .slice (.reg 7)
  | 7 => .unary .shared (.unary .deref (.reg 8))
  | 8 => .reg 38
  | 20 => .unary .slice (.reg 21)
  | 21 => .unary .shared (.unary .deref (.reg 22))
  | 22 => .reg 40
  | 31 => .unary .slice (.reg 32)
  | 32 => .unary .shared (.unary .deref (.reg 33))
  | 33 => .reg 42
  | 37 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]
  | 38 => .unary .shared (.reg 37)
  | 39 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 40 => .unary .shared (.reg 39)
  | 41 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 42 => .unary .shared (.reg 41)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 6]
  | 18 => [.opaque,.reg 20]
  | 32 => [.opaque,.reg 31]
  | 34 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end tupleDraw

namespace productCubics
def definitions : Nat → Term
  | 24 => .unary .slice (.reg 25)
  | 25 => .unary .shared (.unary .deref (.reg 26))
  | 26 => .reg 50
  | 37 => .unary .slice (.reg 38)
  | 38 => .unary .shared (.unary .deref (.reg 39))
  | 39 => .reg 52
  | 49 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 50 => .unary .shared (.reg 49)
  | 51 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]
  | 52 => .unary .shared (.reg 51)
  | _ => .opaque
def arguments : Nat → List Term
  | 18 => []
  | 28 => [.opaque,.reg 24,.opaque]
  | 30 => []
  | 32 => [.opaque,.reg 37]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end productCubics


end FormalProof4FHE.HasteBoots.HayateRustSource
