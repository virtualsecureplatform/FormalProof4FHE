module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist6
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace internalNode
def definitions : Nat → Term
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => []
  | 20 => [.opaque,.opaque]
  | 24 => [.opaque,.opaque]
  | 28 => [.opaque,.opaque]
  | 30 => [.opaque]
  | 34 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨0,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end internalNode

namespace helper97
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

end helper97

namespace helper98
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

end helper98

namespace helper99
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

end helper99

namespace helper100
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

end helper100

namespace helper101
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

end helper101

namespace helper102
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 448)
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .field 1 (.reg 2)
  | 5 => .field 2 (.reg 2)
  | 6 => .field 3 (.reg 2)
  | 8 => .field 5 (.reg 2)
  | 9 => .field 6 (.reg 2)
  | 10 => .field 7 (.reg 2)
  | 11 => .field 0 (.unary .deref (.reg 9))
  | 17 => .unary .slice (.reg 18)
  | 18 => .unary .shared (.unary .deref (.reg 19))
  | 19 => .reg 485
  | 26 => .ret 2
  | 28 => .unary .slice (.reg 29)
  | 29 => .unary .shared (.unary .deref (.reg 30))
  | 30 => .reg 487
  | 63 => .unary .slice (.reg 64)
  | 64 => .unary .shared (.unary .deref (.reg 65))
  | 65 => .reg 491
  | 77 => .unary .slice (.reg 78)
  | 78 => .unary .shared (.unary .deref (.reg 79))
  | 79 => .reg 493
  | 89 => .unary .slice (.reg 90)
  | 90 => .unary .shared (.unary .deref (.reg 91))
  | 91 => .reg 489
  | 101 => .field 7 (.unary .deref (.reg 8))
  | 102 => .field 6 (.unary .deref (.reg 4))
  | 132 => .ret 6
  | 136 => .ret 8
  | 138 => .unary .slice (.reg 139)
  | 139 => .unary .shared (.unary .deref (.reg 140))
  | 140 => .reg 495
  | 149 => .reg 3
  | 151 => .unary .shared (.field 4 (.unary .deref (.reg 4)))
  | 155 => .unary .shared (.unary .deref (.reg 11))
  | 166 => .unary .discriminant (.unary .deref (.reg 457))
  | 207 => .ret 12
  | 260 => .unary .slice (.reg 261)
  | 261 => .unary .shared (.unary .deref (.reg 262))
  | 262 => .reg 497
  | 270 => .unary .slice (.reg 271)
  | 271 => .unary .shared (.unary .deref (.reg 272))
  | 272 => .reg 499
  | 299 => .unary .shared (.unary .deref (.reg 464))
  | 314 => .unary .shared (.unary .deref (.reg 315))
  | 315 => .unary .shared (.field 4 (.unary .deref (.reg 4)))
  | 325 => .ret 16
  | 326 => .reg 3
  | 327 => .unary .shared (.unary .deref (.reg 11))
  | 328 => .unary .shared (.unary .deref (.reg 465))
  | 329 => .unary .shared (.unary .deref (.reg 466))
  | 334 => .unary .shared (.unary .deref (.reg 335))
  | 335 => .unary .shared (.field 4 (.unary .deref (.reg 4)))
  | 338 => .unary .shared (.unary .deref (.reg 339))
  | 339 => .unary .deref (.reg 340)
  | 340 => .unary .shared (.unary .deref (.reg 341))
  | 341 => .unary .shared (.field 1 (.reg 10))
  | 356 => .field 0 (.reg 358)
  | 357 => .field 1 (.reg 358)
  | 358 => .ret 17
  | 359 => .unary .shared (.unary .deref (.reg 360))
  | 360 => .unary .shared (.reg 10)
  | 361 => .reg 26
  | 362 => .field 1 (.unary .deref (.reg 4))
  | 363 => .reg 136
  | 364 => .unary .shared (.unary .deref (.reg 365))
  | 365 => .unary .deref (.reg 366)
  | 366 => .unary .shared (.unary .deref (.reg 367))
  | 367 => .unary .shared (.reg 132)
  | 372 => .unary .shared (.unary .deref (.reg 373))
  | 373 => .unary .deref (.reg 374)
  | 374 => .unary .shared (.unary .deref (.reg 375))
  | 375 => .unary .shared (.reg 325)
  | 379 => .field 0 (.unary .deref (.reg 8))
  | 381 => .reg 6
  | 390 => .reg 417
  | 391 => .unary .branch (.reg 392)
  | 392 => .ret 11
  | 394 => .unary .shared (.unary .deref (.reg 395))
  | 395 => .unary .deref (.reg 396)
  | 396 => .unary .shared (.unary .deref (.reg 397))
  | 397 => .unary .shared (.field 5 (.unary .deref (.reg 4)))
  | 398 => .unary .shared (.unary .deref (.reg 399))
  | 399 => .unary .deref (.reg 400)
  | 400 => .unary .shared (.unary .deref (.reg 401))
  | 401 => .unary .shared (.field 3 (.unary .deref (.reg 4)))
  | 402 => .reg 356
  | 403 => .reg 5
  | 404 => .reg 3
  | 405 => .reg 6
  | 417 => .unary .payload (.reg 391)
  | 418 => .ret 18
  | 419 => .reg 10
  | 420 => .reg 357
  | 421 => .reg 390
  | 427 => .unary .shared (.field 4 (.reg 418))
  | 448 => .reg 418
  | 457 => .field 1 (.unary .deref (.reg 9))
  | 464 => .field 0 (.unary .deref (.reg 11))
  | 465 => .field 1 (.unary .deref (.reg 9))
  | 466 => .field 2 (.unary .deref (.reg 9))
  | 484 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 485 => .unary .shared (.reg 484)
  | 486 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 487 => .unary .shared (.reg 486)
  | 488 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 489 => .unary .shared (.reg 488)
  | 490 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 491 => .unary .shared (.reg 490)
  | 492 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 493 => .unary .shared (.reg 492)
  | 494 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 495 => .unary .shared (.reg 494)
  | 496 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 497 => .unary .shared (.reg 496)
  | 498 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 499 => .unary .shared (.reg 498)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.opaque,.reg 17,.opaque]
  | 10 => [.opaque,.reg 28]
  | 38 => [.opaque,.reg 89,.opaque]
  | 50 => [.opaque,.reg 101,.reg 102]
  | 76 => [.opaque,.reg 63]
  | 94 => [.opaque,.opaque,.opaque]
  | 98 => [.opaque,.reg 77,.opaque]
  | 100 => [.opaque,.reg 138]
  | 132 => [.reg 299,.opaque,.opaque,.opaque,.opaque,.opaque,.reg 314,.opaque]
  | 138 => [.reg 155,.opaque,.opaque,.opaque]
  | 176 => [.reg 326,.reg 327,.reg 328,.reg 329,.opaque,.reg 334,.opaque,.opaque,.reg 338,.opaque]
  | 212 => [.reg 359,.reg 361,.reg 362,.reg 363,.reg 364,.opaque,.reg 372,.opaque,.opaque,.opaque,.reg 379,.opaque,.reg 381,.opaque,.opaque]
  | 240 => [.opaque,.reg 394,.reg 398,.reg 402,.reg 403,.reg 404,.reg 405,.opaque,.opaque]
  | 248 => [.opaque,.opaque,.opaque,.opaque,.opaque]
  | 260 => [.opaque,.opaque,.opaque]
  | 274 => [.reg 419,.reg 420,.reg 421]
  | 334 => [.opaque,.reg 260,.opaque]
  | 342 => [.opaque,.reg 270]
  | 376 => [.unary .result (.reg 0)]
  | 412 => [.unary .result (.reg 0)]
  | 414 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 57 => .reg 149
  | 61 => .reg 151
  | 80 => .reg 166
  | 129 => .reg 207
  | 155 => .unary .length (.reg 427)
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper102

namespace helper103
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

end helper103

namespace helper104
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .unary .length (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 3))
  | 7 => .unary .shared (.unary .deref (.reg 1))
  | 8 => .reg 2
  | 20 => .named "algebra::goldilocks::impl::FIXED_LE_BYTES"
  | 21 => .unary .discriminant (.reg 20)
  | _ => .opaque
def arguments : Nat → List Term
  | 12 => [.reg 7,.size 0,.reg 8,.opaque]
  | 20 => []
  | 78 => [.opaque]
  | 96 => []
  | 98 => []
  | 108 => [.opaque,.opaque]
  | 114 => [.opaque]
  | 120 => []
  | _ => []
def observations : Nat → Term
  | 3 => .reg 5
  | 19 => .reg 21
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper104

namespace helper105
def definitions : Nat → Term
  | 5 => .arg 4
  | 6 => .arg 5
  | 11 => .unary .shared (.reg 5)
  | 20 => .unary .shared (.reg 6)
  | _ => .opaque
def arguments : Nat → List Term
  | 14 => [.reg 11,.opaque]
  | 16 => [.reg 20,.opaque]
  | 34 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper105

namespace helper106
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

end helper106

namespace extensionFixed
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

end extensionFixed

namespace tableCallback
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .unary .shared (.unary .deref (.reg 9))
  | 5 => .unary .shared (.unary .deref (.reg 10))
  | 6 => .unary .deref (.reg 11)
  | 7 => .unary .deref (.reg 12)
  | 8 => .reg 3
  | 9 => .field 0 (.unary .deref (.reg 1))
  | 10 => .field 1 (.unary .deref (.reg 1))
  | 11 => .field 2 (.unary .deref (.reg 1))
  | 12 => .field 3 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.reg 4,.reg 5,.reg 6,.reg 7,.reg 8]
  | 4 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨3,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end tableCallback

namespace helper109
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

end helper109

namespace helper110
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 331)
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .field 1 (.reg 2)
  | 5 => .field 2 (.reg 2)
  | 6 => .field 3 (.reg 2)
  | 8 => .field 5 (.reg 2)
  | 9 => .field 6 (.reg 2)
  | 10 => .field 7 (.reg 2)
  | 11 => .field 0 (.unary .deref (.reg 9))
  | 17 => .unary .slice (.reg 18)
  | 18 => .unary .shared (.unary .deref (.reg 19))
  | 19 => .reg 362
  | 26 => .ret 2
  | 28 => .unary .slice (.reg 29)
  | 29 => .unary .shared (.unary .deref (.reg 30))
  | 30 => .reg 364
  | 63 => .unary .slice (.reg 64)
  | 64 => .unary .shared (.unary .deref (.reg 65))
  | 65 => .reg 368
  | 77 => .unary .slice (.reg 78)
  | 78 => .unary .shared (.unary .deref (.reg 79))
  | 79 => .reg 370
  | 89 => .unary .slice (.reg 90)
  | 90 => .unary .shared (.unary .deref (.reg 91))
  | 91 => .reg 366
  | 101 => .field 7 (.unary .deref (.reg 8))
  | 102 => .field 6 (.unary .deref (.reg 4))
  | 132 => .ret 6
  | 136 => .ret 8
  | 138 => .unary .slice (.reg 139)
  | 139 => .unary .shared (.unary .deref (.reg 140))
  | 140 => .reg 372
  | 149 => .reg 3
  | 151 => .unary .shared (.field 4 (.unary .deref (.reg 4)))
  | 155 => .unary .shared (.unary .deref (.reg 11))
  | 167 => .unary .shared (.unary .deref (.reg 340))
  | 185 => .unary .shared (.unary .deref (.reg 342))
  | 200 => .unary .shared (.unary .deref (.reg 201))
  | 201 => .unary .shared (.field 4 (.unary .deref (.reg 4)))
  | 211 => .ret 13
  | 212 => .reg 3
  | 213 => .unary .shared (.unary .deref (.reg 11))
  | 214 => .unary .shared (.unary .deref (.reg 343))
  | 215 => .unary .shared (.unary .deref (.reg 344))
  | 220 => .unary .shared (.unary .deref (.reg 221))
  | 221 => .unary .shared (.field 4 (.unary .deref (.reg 4)))
  | 224 => .unary .shared (.unary .deref (.reg 225))
  | 225 => .unary .deref (.reg 226)
  | 226 => .unary .shared (.unary .deref (.reg 227))
  | 227 => .unary .shared (.field 1 (.reg 10))
  | 239 => .field 0 (.reg 241)
  | 240 => .field 1 (.reg 241)
  | 241 => .ret 14
  | 242 => .unary .shared (.unary .deref (.reg 243))
  | 243 => .unary .shared (.reg 10)
  | 244 => .reg 26
  | 245 => .field 1 (.unary .deref (.reg 4))
  | 246 => .reg 136
  | 247 => .unary .shared (.unary .deref (.reg 248))
  | 248 => .unary .deref (.reg 249)
  | 249 => .unary .shared (.unary .deref (.reg 250))
  | 250 => .unary .shared (.reg 132)
  | 255 => .unary .shared (.unary .deref (.reg 256))
  | 256 => .unary .deref (.reg 257)
  | 257 => .unary .shared (.unary .deref (.reg 258))
  | 258 => .unary .shared (.reg 211)
  | 262 => .field 0 (.unary .deref (.reg 8))
  | 264 => .reg 6
  | 273 => .reg 300
  | 274 => .unary .branch (.reg 275)
  | 275 => .ret 12
  | 277 => .unary .shared (.unary .deref (.reg 278))
  | 278 => .unary .deref (.reg 279)
  | 279 => .unary .shared (.unary .deref (.reg 280))
  | 280 => .unary .shared (.field 5 (.unary .deref (.reg 4)))
  | 281 => .unary .shared (.unary .deref (.reg 282))
  | 282 => .unary .deref (.reg 283)
  | 283 => .unary .shared (.unary .deref (.reg 284))
  | 284 => .unary .shared (.field 3 (.unary .deref (.reg 4)))
  | 285 => .reg 239
  | 286 => .reg 5
  | 287 => .reg 3
  | 288 => .reg 6
  | 300 => .unary .payload (.reg 274)
  | 301 => .ret 15
  | 302 => .reg 10
  | 303 => .reg 240
  | 304 => .reg 273
  | 310 => .unary .shared (.field 4 (.reg 301))
  | 331 => .reg 301
  | 340 => .field 1 (.unary .deref (.reg 9))
  | 342 => .field 0 (.unary .deref (.reg 11))
  | 343 => .field 1 (.unary .deref (.reg 9))
  | 344 => .field 2 (.unary .deref (.reg 9))
  | 361 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 362 => .unary .shared (.reg 361)
  | 363 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 364 => .unary .shared (.reg 363)
  | 365 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 366 => .unary .shared (.reg 365)
  | 367 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 368 => .unary .shared (.reg 367)
  | 369 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 370 => .unary .shared (.reg 369)
  | 371 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 372 => .unary .shared (.reg 371)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.opaque,.reg 17,.opaque]
  | 10 => [.opaque,.reg 28]
  | 38 => [.opaque,.reg 89,.opaque]
  | 50 => [.opaque,.reg 101,.reg 102]
  | 76 => [.opaque,.reg 63]
  | 94 => [.opaque,.opaque,.opaque]
  | 98 => [.opaque,.reg 77,.opaque]
  | 100 => [.opaque,.reg 138]
  | 132 => [.reg 185,.opaque,.opaque,.opaque,.opaque,.opaque,.reg 200,.opaque]
  | 138 => [.reg 155,.opaque,.opaque,.opaque]
  | 178 => [.reg 212,.reg 213,.reg 214,.reg 215,.opaque,.reg 220,.opaque,.opaque,.reg 224,.opaque]
  | 180 => [.opaque,.opaque]
  | 208 => [.reg 242,.reg 244,.reg 245,.reg 246,.reg 247,.opaque,.reg 255,.opaque,.opaque,.opaque,.reg 262,.opaque,.reg 264,.opaque,.opaque]
  | 224 => [.opaque,.reg 277,.reg 281,.reg 285,.reg 286,.reg 287,.reg 288,.opaque,.opaque]
  | 234 => [.reg 302,.reg 303,.reg 304]
  | 298 => [.unary .result (.reg 0)]
  | 308 => [.unary .result (.reg 0)]
  | 310 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 57 => .reg 149
  | 61 => .reg 151
  | 85 => .reg 167
  | 130 => .unary .length (.reg 310)
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper110

namespace helper111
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

end helper111


end FormalProof4FHE.HasteBoots.HayateRustSource
