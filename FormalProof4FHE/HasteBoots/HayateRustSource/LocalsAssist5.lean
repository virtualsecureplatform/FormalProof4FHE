module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist5
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace drawRows
def definitions : Nat → Term
  | 13 => .unary .slice (.reg 14)
  | 14 => .unary .shared (.unary .deref (.reg 15))
  | 15 => .reg 17
  | 16 => .bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]
  | 17 => .unary .shared (.reg 16)
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.opaque,.reg 13]
  | 10 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end drawRows

namespace helper81
def definitions : Nat → Term
  | 2 => .arg 1
  | 10 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 54 => [.opaque,.opaque]
  | 72 => []
  | 74 => []
  | 76 => []
  | _ => []
def observations : Nat → Term
  | 3 => .unary .length (.reg 10)
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper81

namespace multiPath
def definitions : Nat → Term
  | 3 => .arg 2
  | 9 => .unary .shared (.unary .deref (.reg 3))
  | _ => .opaque
def arguments : Nat → List Term
  | 6 => []
  | 58 => []
  | 134 => []
  | 206 => [.opaque,.opaque,.opaque,.opaque]
  | _ => []
def observations : Nat → Term
  | 6 => .unary .length (.reg 9)
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end multiPath

namespace helper83
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque]
  | 4 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper83

namespace stackedBind
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 114)
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .field 0 (.binary .idx (.unary .deref (.reg 4)) (.reg 14))
  | 14 => .size 0
  | 17 => .field 2 (.reg 18)
  | 18 => .unary .shared (.unary .deref (.reg 13))
  | 27 => .reg 40
  | 28 => .unary .branch (.reg 29)
  | 29 => .unary .orElse (.reg 30)
  | 30 => .binary .checkedAdd (.reg 31) (.reg 33)
  | 31 => .field 1 (.reg 32)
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

end stackedBind

namespace helper85
def definitions : Nat → Term
  | 2 => .arg 1
  | 10 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 54 => [.opaque,.opaque]
  | 72 => []
  | 74 => []
  | 76 => []
  | _ => []
def observations : Nat → Term
  | 3 => .unary .length (.reg 10)
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper85

namespace helper86
def definitions : Nat → Term
  | 2 => .arg 1
  | 10 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 54 => [.opaque,.opaque]
  | 72 => []
  | 74 => []
  | 76 => []
  | _ => []
def observations : Nat → Term
  | 3 => .unary .length (.reg 10)
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper86

namespace plainDigest
def definitions : Nat → Term
  | 0 => .ret 3
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => []
  | 22 => [.opaque,.opaque]
  | 36 => [.opaque]
  | 44 => [.opaque,.opaque]
  | 52 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨1,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end plainDigest

namespace helper88
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 526)
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 9 => .unary .length (.reg 10)
  | 10 => .unary .shared (.unary .deref (.reg 3))
  | 12 => .reg 9
  | 18 => .ret 1
  | 19 => .unary .shared (.unary .deref (.reg 1))
  | 20 => .unary .roundCount (.reg 21)
  | 21 => .unary .shared (.unary .deref (.reg 1))
  | 80 => .unary .shared (.unary .deref (.reg 81))
  | 81 => .unary .shared (.reg 18)
  | 82 => .unary .shared (.unary .deref (.reg 3))
  | 83 => .unary .shared (.unary .deref (.reg 84))
  | 84 => .unary .deref (.reg 85)
  | 85 => .unary .shared (.unary .deref (.reg 86))
  | 86 => .unary .shared (.field 0 (.unary .deref (.reg 5)))
  | 87 => .unary .shared (.unary .deref (.reg 88))
  | 88 => .unary .deref (.reg 89)
  | 89 => .unary .shared (.unary .deref (.reg 90))
  | 90 => .unary .shared (.field 1 (.unary .deref (.reg 5)))
  | 91 => .unary .shared (.unary .deref (.reg 92))
  | 92 => .unary .deref (.reg 93)
  | 93 => .unary .shared (.unary .deref (.reg 94))
  | 94 => .unary .shared (.field 2 (.unary .deref (.reg 5)))
  | 102 => .unary .slice (.reg 103)
  | 103 => .unary .shared (.unary .deref (.reg 104))
  | 104 => .reg 552
  | 115 => .reg 6
  | 128 => .unary .slice (.reg 129)
  | 129 => .unary .shared (.unary .deref (.reg 130))
  | 130 => .reg 556
  | 138 => .unary .shared (.field 3 (.unary .deref (.reg 5)))
  | 140 => .ret 4
  | 142 => .unary .slice (.reg 143)
  | 143 => .unary .shared (.unary .deref (.reg 144))
  | 144 => .reg 554
  | 147 => .field 2 (.reg 148)
  | 148 => .ret 15
  | 149 => .unary .shared (.unary .deref (.reg 4))
  | 150 => .reg 140
  | 151 => .unary .shared (.unary .deref (.reg 152))
  | 152 => .unary .shared (.field 3 (.unary .deref (.reg 5)))
  | 153 => .reg 7
  | 154 => .unary .discriminant (.reg 7)
  | 158 => .unary .slice (.reg 159)
  | 159 => .unary .shared (.unary .deref (.reg 160))
  | 160 => .reg 558
  | 163 => .unary .deref (.reg 164)
  | 164 => .binary .index (.reg 165) (.size 0)
  | 165 => .unary .shared (.field 2 (.unary .deref (.reg 1)))
  | 166 => .reg 179
  | 167 => .unary .branch (.reg 168)
  | 168 => .ret 7
  | 170 => .unary .shared (.unary .deref (.reg 171))
  | 171 => .unary .deref (.reg 172)
  | 172 => .unary .shared (.unary .deref (.reg 173))
  | 173 => .unary .shared (.field 4 (.unary .deref (.reg 5)))
  | 174 => .reg 147
  | 175 => .reg 163
  | 179 => .unary .payload (.reg 167)
  | 180 => .ret 16
  | 181 => .reg 166
  | 182 => .field 0 (.unary .deref (.reg 1))
  | 183 => .reg 20
  | 216 => .reg 243
  | 217 => .unary .branch (.reg 218)
  | 218 => .ret 8
  | 219 => .unary .shared (.unary .deref (.reg 220))
  | 220 => .unary .deref (.reg 221)
  | 221 => .unary .shared (.unary .deref (.reg 222))
  | 222 => .unary .shared (.field 7 (.unary .deref (.reg 5)))
  | 223 => .unary .shared (.unary .deref (.reg 224))
  | 224 => .unary .deref (.reg 225)
  | 225 => .unary .shared (.unary .deref (.reg 226))
  | 226 => .unary .shared (.field 2 (.unary .deref (.reg 1)))
  | 227 => .field 8 (.unary .deref (.reg 1))
  | 228 => .unary .shared (.unary .deref (.reg 1))
  | 238 => .reg 180
  | 243 => .unary .payload (.reg 217)
  | 246 => .unary .slice (.reg 247)
  | 247 => .unary .shared (.unary .deref (.reg 248))
  | 248 => .reg 560
  | 249 => .unary .shared (.unary .deref (.reg 250))
  | 250 => .unary .shared (.field 8 (.unary .deref (.reg 5)))
  | 254 => .field 7 (.unary .deref (.reg 1))
  | 255 => .field 10 (.unary .deref (.reg 5))
  | 298 => .reg 20
  | 300 => .unary .shared (.field 9 (.unary .deref (.reg 5)))
  | 443 => .reg 471
  | 444 => .unary .branch (.reg 445)
  | 445 => .ret 12
  | 446 => .unary .shared (.unary .deref (.reg 447))
  | 447 => .unary .shared (.reg 18)
  | 461 => .unary .shared (.unary .deref (.reg 462))
  | 462 => .unary .shared (.field 9 (.unary .deref (.reg 5)))
  | 471 => .unary .payload (.reg 444)
  | 472 => .ret 17
  | 473 => .unary .shared (.unary .deref (.reg 474))
  | 474 => .unary .deref (.reg 475)
  | 475 => .unary .shared (.unary .deref (.reg 476))
  | 476 => .unary .shared (.field 0 (.unary .deref (.reg 443)))
  | 484 => .unary .shared (.unary .deref (.reg 485))
  | 485 => .unary .deref (.reg 486)
  | 486 => .unary .shared (.unary .deref (.reg 487))
  | 487 => .unary .shared (.field 1 (.reg 216))
  | 488 => .unary .shared (.unary .deref (.reg 489))
  | 489 => .unary .deref (.reg 490)
  | 490 => .unary .shared (.unary .deref (.reg 491))
  | 491 => .unary .shared (.field 8 (.unary .deref (.reg 5)))
  | 492 => .field 5 (.unary .deref (.reg 1))
  | 513 => .ret 18
  | 514 => .unary .shared (.unary .deref (.reg 515))
  | 515 => .unary .shared (.reg 216)
  | 516 => .unary .shared (.unary .deref (.reg 517))
  | 517 => .unary .deref (.reg 518)
  | 518 => .unary .shared (.unary .deref (.reg 519))
  | 519 => .unary .shared (.field 8 (.unary .deref (.reg 5)))
  | 520 => .field 5 (.unary .deref (.reg 1))
  | 526 => .reg 140
  | 551 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]
  | 552 => .unary .shared (.reg 551)
  | 553 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]
  | 554 => .unary .shared (.reg 553)
  | 555 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]
  | 556 => .unary .shared (.reg 555)
  | 557 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]
  | 558 => .unary .shared (.reg 557)
  | 559 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 560 => .unary .shared (.reg 559)
  | _ => .opaque
def arguments : Nat → List Term
  | 24 => [.reg 19]
  | 118 => [.flag false,.reg 80,.reg 82,.reg 83,.reg 87,.reg 91,.opaque]
  | 128 => [.opaque,.reg 102,.opaque]
  | 162 => [.opaque,.reg 142]
  | 164 => [.opaque,.reg 128,.opaque]
  | 170 => [.reg 149,.reg 150,.reg 151,.reg 153]
  | 178 => [.opaque,.reg 158,.opaque]
  | 190 => [.opaque,.reg 170,.reg 174,.reg 175,.size 0]
  | 200 => [.reg 181,.reg 182,.reg 183]
  | 236 => [.reg 219,.reg 223,.reg 227,.reg 228,.opaque,.opaque,.reg 238,.opaque]
  | 246 => [.opaque,.reg 246,.reg 249]
  | 254 => [.opaque,.reg 254,.reg 255]
  | 282 => [.opaque,.opaque,.opaque]
  | 312 => [.reg 446,.opaque,.opaque,.opaque,.opaque,.opaque,.reg 461,.opaque]
  | 316 => [.opaque,.opaque,.opaque,.opaque]
  | 344 => [.opaque,.opaque]
  | 358 => [.reg 473,.opaque,.opaque,.opaque,.opaque,.reg 484,.reg 488,.reg 492]
  | 444 => [.reg 514,.reg 516,.reg 520,.opaque]
  | 522 => [.unary .result (.reg 0)]
  | 532 => [.unary .result (.reg 0)]
  | 534 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 3 => .reg 12
  | 69 => .reg 115
  | 76 => .reg 138
  | 89 => .reg 154
  | 148 => .reg 298
  | 153 => .reg 300
  | 183 => .reg 472
  | 226 => .reg 513
  | _ => .opaque
def equations : Equations := ⟨8,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper88

namespace helper89
def definitions : Nat → Term
  | 2 => .arg 1
  | 10 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 54 => [.opaque,.opaque]
  | 72 => []
  | 74 => []
  | 76 => []
  | _ => []
def observations : Nat → Term
  | 3 => .unary .length (.reg 10)
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper89

namespace helper90
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .field 1 (.reg 2)
  | 6 => .unary .discriminant (.unary .deref (.reg 72))
  | 51 => .unary .shared (.unary .deref (.reg 52))
  | 52 => .unary .shared (.unary .deref (.reg 75))
  | 58 => .ret 1
  | 61 => .reg 4
  | 62 => .unary .shared (.unary .deref (.reg 3))
  | 72 => .field 0 (.unary .deref (.reg 1))
  | 75 => .field 1 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => []
  | 18 => []
  | 50 => [.opaque,.reg 61,.reg 62,.opaque,.opaque]
  | 78 => [.reg 51,.opaque,.opaque]
  | _ => []
def observations : Nat → Term
  | 28 => .reg 58
  | 45 => .reg 6
  | _ => .opaque
def equations : Equations := ⟨4,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper90

namespace helper91
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .unary .shared (.unary .deref (.reg 1))
  | 6 => .unary .shared (.unary .deref (.reg 2))
  | 7 => .reg 3
  | 8 => .reg 4
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 5,.reg 6,.reg 7,.reg 8,.opaque,.opaque]
  | 4 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper91

namespace helper92
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 6 => []
  | 14 => [.opaque]
  | 18 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper92

namespace extensionHash
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque]
  | 4 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end extensionHash

namespace helper94
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 5 => .unary .shared (.field 0 (.unary .deref (.reg 154)))
  | 6 => .unary .shared (.field 1 (.unary .deref (.reg 155)))
  | 28 => .unary .length (.reg 29)
  | 29 => .unary .shared (.unary .deref (.reg 6))
  | 64 => .unary .shared (.unary .deref (.reg 65))
  | 65 => .unary .shared (.unary .deref (.reg 165))
  | 129 => .unary .shared (.unary .deref (.reg 130))
  | 130 => .unary .shared (.unary .deref (.reg 172))
  | 136 => .ret 2
  | 137 => .unary .shared (.unary .deref (.reg 5))
  | 138 => .unary .deref (.reg 175)
  | 139 => .unary .shared (.unary .deref (.reg 140))
  | 140 => .unary .deref (.reg 141)
  | 141 => .unary .shared (.unary .deref (.reg 142))
  | 142 => .unary .shared (.unary .deref (.reg 176))
  | 154 => .field 1 (.reg 3)
  | 155 => .field 1 (.reg 3)
  | 165 => .field 4 (.unary .deref (.reg 1))
  | 172 => .field 4 (.unary .deref (.reg 1))
  | 175 => .field 5 (.unary .deref (.reg 1))
  | 176 => .field 1 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 58 => []
  | 122 => [.reg 64,.opaque,.opaque]
  | 128 => [.reg 137,.reg 138,.reg 139,.opaque,.opaque]
  | 150 => []
  | 156 => [.reg 129,.opaque,.opaque]
  | _ => []
def observations : Nat → Term
  | 19 => .reg 28
  | 69 => .reg 136
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper94

namespace liftDigest
def definitions : Nat → Term
  | 0 => .ret 3
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => []
  | 24 => [.opaque,.opaque]
  | 38 => [.opaque]
  | 42 => [.opaque,.opaque]
  | 52 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨1,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end liftDigest


end FormalProof4FHE.HasteBoots.HayateRustSource
