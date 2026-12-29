module
public import FormalProof4FHE.HasteBoots.HayateRustSource.BlocksAssist4
public import FormalProof4FHE.HasteBoots.HayateRustLocals

@[expose] public section
-- Generated from local reads by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 30000000

namespace plainCube
def definitions : Nat → Term
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .unary .shared (.unary .deref (.reg 5))
  | 5 => .unary .deref (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .unary .shared (.unary .deref (.reg 10))
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .field 5 (.unary .deref (.reg 11))
  | 10 => .field 0 (.reg 1)
  | 11 => .field 1 (.reg 1)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 4,.reg 8,.reg 9]
  | 8 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end plainCube

namespace variableStep
def definitions : Nat → Term
  | 7 => .unary .slice (.reg 8)
  | 8 => .unary .shared (.unary .deref (.reg 9))
  | 9 => .reg 33
  | 18 => .unary .slice (.reg 19)
  | 19 => .unary .shared (.unary .deref (.reg 20))
  | 20 => .reg 35
  | 32 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]
  | 33 => .unary .shared (.reg 32)
  | 34 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]
  | 35 => .unary .shared (.reg 34)
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 7,.opaque]
  | 4 => [.opaque,.reg 18]
  | 24 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end variableStep

namespace liftCube
def definitions : Nat → Term
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .unary .shared (.unary .deref (.reg 5))
  | 5 => .unary .deref (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .unary .shared (.unary .deref (.reg 10))
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .field 5 (.field 3 (.unary .deref (.reg 11)))
  | 10 => .field 0 (.reg 1)
  | 11 => .field 1 (.reg 1)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 4,.reg 8,.reg 9]
  | 8 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end liftCube

namespace hiddenCube
def definitions : Nat → Term
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.reg 2)
  | 4 => .unary .shared (.unary .deref (.reg 5))
  | 5 => .unary .deref (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .unary .shared (.unary .deref (.reg 10))
  | 8 => .unary .shared (.unary .deref (.reg 3))
  | 9 => .field 5 (.field 3 (.unary .deref (.reg 11)))
  | 10 => .field 0 (.reg 1)
  | 11 => .field 1 (.reg 1)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 4,.reg 8,.reg 9]
  | 8 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end hiddenCube

namespace plainContext
def definitions : Nat → Term
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .unary .shared (.unary .deref (.reg 3))
  | 3 => .unary .shared (.reg 4)
  | 4 => .binary .prepend (.reg 5) (.binary .prepend (.reg 8) (.binary .pair (.size 6) (.reg 11)))
  | 5 => .unary .slice (.reg 6)
  | 6 => .unary .shared (.unary .deref (.reg 7))
  | 7 => .reg 13
  | 8 => .bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]
  | 11 => .reg 1
  | 12 => .bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]
  | 13 => .unary .shared (.reg 12)
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.reg 2]
  | 18 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨8,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end plainContext

namespace helper69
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

end helper69

namespace helper70
def definitions : Nat → Term
  | 0 => .unary .ok (.reg 966)
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 8 => .unary .shared (.field 3 (.unary .deref (.reg 1)))
  | 9 => .unary .roundCount (.reg 10)
  | 10 => .unary .shared (.unary .deref (.reg 8))
  | 11 => .unary .length (.reg 12)
  | 12 => .unary .shared (.unary .deref (.reg 3))
  | 14 => .reg 11
  | 63 => .field 2 (.reg 64)
  | 64 => .reg 80
  | 65 => .unary .branch (.reg 66)
  | 66 => .ret 30
  | 67 => .unary .shared (.unary .deref (.reg 4))
  | 68 => .unary .shared (.unary .deref (.reg 69))
  | 69 => .unary .deref (.reg 70)
  | 70 => .unary .shared (.unary .deref (.reg 71))
  | 71 => .unary .shared (.field 3 (.unary .deref (.reg 5)))
  | 72 => .unary .shared (.unary .deref (.reg 73))
  | 73 => .unary .deref (.reg 74)
  | 74 => .unary .shared (.unary .deref (.reg 75))
  | 75 => .unary .shared (.field 4 (.unary .deref (.reg 5)))
  | 76 => .field 2 (.unary .deref (.reg 1))
  | 80 => .unary .payload (.reg 65)
  | 139 => .ret 1
  | 140 => .unary .shared (.unary .deref (.reg 1))
  | 144 => .unary .shared (.unary .deref (.reg 145))
  | 145 => .unary .shared (.reg 139)
  | 146 => .unary .shared (.unary .deref (.reg 3))
  | 147 => .unary .shared (.unary .deref (.reg 148))
  | 148 => .unary .deref (.reg 149)
  | 149 => .unary .shared (.unary .deref (.reg 150))
  | 150 => .unary .shared (.field 0 (.unary .deref (.reg 5)))
  | 151 => .unary .shared (.unary .deref (.reg 152))
  | 152 => .unary .deref (.reg 153)
  | 153 => .unary .shared (.unary .deref (.reg 154))
  | 154 => .unary .shared (.field 1 (.unary .deref (.reg 5)))
  | 155 => .unary .shared (.unary .deref (.reg 156))
  | 156 => .unary .deref (.reg 157)
  | 157 => .unary .shared (.unary .deref (.reg 158))
  | 158 => .unary .shared (.field 2 (.unary .deref (.reg 5)))
  | 166 => .unary .slice (.reg 167)
  | 167 => .unary .shared (.unary .deref (.reg 168))
  | 168 => .reg 996
  | 179 => .ret 4
  | 181 => .unary .slice (.reg 182)
  | 182 => .unary .shared (.unary .deref (.reg 183))
  | 183 => .reg 998
  | 188 => .unary .slice (.reg 189)
  | 189 => .unary .shared (.unary .deref (.reg 190))
  | 190 => .reg 1000
  | 191 => .unary .shared (.unary .deref (.reg 192))
  | 192 => .unary .shared (.field 3 (.unary .deref (.reg 5)))
  | 193 => .ret 6
  | 195 => .unary .slice (.reg 196)
  | 196 => .unary .shared (.unary .deref (.reg 197))
  | 197 => .reg 1002
  | 214 => .unary .slice (.reg 215)
  | 215 => .unary .shared (.unary .deref (.reg 216))
  | 216 => .reg 1008
  | 219 => .unary .slice (.reg 220)
  | 220 => .unary .shared (.unary .deref (.reg 221))
  | 221 => .reg 1006
  | 230 => .unary .slice (.reg 231)
  | 231 => .unary .shared (.unary .deref (.reg 232))
  | 232 => .reg 1004
  | 233 => .unary .shared (.unary .deref (.reg 234))
  | 234 => .unary .shared (.field 4 (.unary .deref (.reg 5)))
  | 262 => .unary .slice (.reg 263)
  | 263 => .unary .shared (.unary .deref (.reg 264))
  | 264 => .reg 1014
  | 276 => .unary .slice (.reg 277)
  | 277 => .unary .shared (.unary .deref (.reg 278))
  | 278 => .reg 1020
  | 283 => .unary .shared (.field 13 (.unary .deref (.reg 5)))
  | 285 => .ret 10
  | 287 => .reg 63
  | 288 => .unary .discriminant (.reg 6)
  | 292 => .unary .slice (.reg 293)
  | 293 => .unary .shared (.unary .deref (.reg 294))
  | 294 => .reg 1010
  | 297 => .unary .shared (.field 13 (.unary .deref (.reg 5)))
  | 298 => .unary .discriminant (.unary .deref (.reg 297))
  | 302 => .unary .slice (.reg 303)
  | 303 => .unary .shared (.unary .deref (.reg 304))
  | 304 => .reg 1012
  | 307 => .ret 14
  | 309 => .unary .slice (.reg 310)
  | 310 => .unary .shared (.unary .deref (.reg 311))
  | 311 => .reg 1016
  | 312 => .ret 15
  | 314 => .unary .slice (.reg 315)
  | 315 => .unary .shared (.unary .deref (.reg 316))
  | 316 => .reg 1018
  | 333 => .unary .slice (.reg 334)
  | 334 => .unary .shared (.unary .deref (.reg 335))
  | 335 => .reg 1022
  | 336 => .ret 31
  | 337 => .unary .shared (.unary .deref (.reg 4))
  | 338 => .unary .shared (.unary .deref (.reg 339))
  | 339 => .unary .deref (.reg 340)
  | 340 => .unary .shared (.unary .deref (.reg 341))
  | 341 => .unary .shared (.field 3 (.unary .deref (.reg 5)))
  | 342 => .unary .shared (.unary .deref (.reg 343))
  | 343 => .unary .deref (.reg 344)
  | 344 => .unary .shared (.unary .deref (.reg 345))
  | 345 => .unary .shared (.field 4 (.unary .deref (.reg 5)))
  | 346 => .unary .shared (.unary .deref (.reg 347))
  | 347 => .unary .deref (.reg 348)
  | 348 => .unary .shared (.unary .deref (.reg 349))
  | 349 => .unary .shared (.reg 285)
  | 350 => .reg 307
  | 351 => .reg 312
  | 352 => .unary .shared (.unary .deref (.reg 353))
  | 353 => .unary .shared (.field 13 (.unary .deref (.reg 5)))
  | 354 => .reg 6
  | 355 => .unary .shared (.unary .deref (.reg 356))
  | 356 => .unary .deref (.reg 357)
  | 357 => .unary .shared (.unary .deref (.reg 358))
  | 358 => .unary .shared (.field 5 (.unary .deref (.reg 5)))
  | 373 => .ret 18
  | 374 => .unary .shared (.unary .deref (.reg 8))
  | 375 => .unary .deref (.reg 376)
  | 376 => .binary .index (.reg 377) (.size 0)
  | 377 => .unary .shared (.field 2 (.unary .deref (.reg 8)))
  | 378 => .reg 391
  | 379 => .unary .branch (.reg 380)
  | 380 => .ret 19
  | 382 => .unary .shared (.unary .deref (.reg 383))
  | 383 => .unary .deref (.reg 384)
  | 384 => .unary .shared (.unary .deref (.reg 385))
  | 385 => .unary .shared (.field 6 (.unary .deref (.reg 5)))
  | 386 => .reg 336
  | 387 => .reg 375
  | 391 => .unary .payload (.reg 379)
  | 392 => .ret 32
  | 393 => .reg 378
  | 394 => .field 0 (.unary .deref (.reg 8))
  | 395 => .reg 9
  | 427 => .reg 454
  | 428 => .unary .branch (.reg 429)
  | 429 => .ret 20
  | 430 => .unary .shared (.unary .deref (.reg 431))
  | 431 => .unary .deref (.reg 432)
  | 432 => .unary .shared (.unary .deref (.reg 433))
  | 433 => .unary .shared (.field 9 (.unary .deref (.reg 5)))
  | 434 => .unary .shared (.unary .deref (.reg 435))
  | 435 => .unary .deref (.reg 436)
  | 436 => .unary .shared (.unary .deref (.reg 437))
  | 437 => .unary .shared (.field 2 (.unary .deref (.reg 8)))
  | 438 => .field 8 (.unary .deref (.reg 8))
  | 439 => .unary .shared (.unary .deref (.reg 8))
  | 449 => .reg 392
  | 454 => .unary .payload (.reg 428)
  | 457 => .unary .slice (.reg 458)
  | 458 => .unary .shared (.unary .deref (.reg 459))
  | 459 => .reg 1024
  | 460 => .unary .shared (.unary .deref (.reg 461))
  | 461 => .unary .shared (.field 10 (.unary .deref (.reg 5)))
  | 465 => .field 7 (.unary .deref (.reg 8))
  | 466 => .field 12 (.unary .deref (.reg 5))
  | 509 => .reg 9
  | 511 => .unary .shared (.field 11 (.unary .deref (.reg 5)))
  | 567 => .unary .shared (.unary .deref (.reg 568))
  | 568 => .unary .shared (.reg 139)
  | 573 => .ret 26
  | 626 => .unary .slice (.reg 627)
  | 627 => .unary .shared (.unary .deref (.reg 628))
  | 628 => .reg 1026
  | 636 => .unary .slice (.reg 637)
  | 637 => .unary .shared (.unary .deref (.reg 638))
  | 638 => .reg 1028
  | 870 => .reg 898
  | 871 => .unary .branch (.reg 872)
  | 872 => .ret 24
  | 873 => .unary .shared (.unary .deref (.reg 874))
  | 874 => .unary .shared (.reg 373)
  | 888 => .unary .shared (.unary .deref (.reg 889))
  | 889 => .unary .shared (.field 11 (.unary .deref (.reg 5)))
  | 898 => .unary .payload (.reg 871)
  | 899 => .ret 33
  | 900 => .unary .shared (.unary .deref (.reg 901))
  | 901 => .unary .deref (.reg 902)
  | 902 => .unary .shared (.unary .deref (.reg 903))
  | 903 => .unary .shared (.field 0 (.unary .deref (.reg 870)))
  | 911 => .unary .shared (.unary .deref (.reg 912))
  | 912 => .unary .deref (.reg 913)
  | 913 => .unary .shared (.unary .deref (.reg 914))
  | 914 => .unary .shared (.field 1 (.reg 427))
  | 915 => .unary .shared (.unary .deref (.reg 916))
  | 916 => .unary .deref (.reg 917)
  | 917 => .unary .shared (.unary .deref (.reg 918))
  | 918 => .unary .shared (.field 10 (.unary .deref (.reg 5)))
  | 919 => .field 5 (.unary .deref (.reg 8))
  | 921 => .reg 933
  | 922 => .unary .branch (.reg 923)
  | 923 => .ret 34
  | 924 => .reg 7
  | 933 => .unary .payload (.reg 922)
  | 940 => .ret 35
  | 941 => .unary .shared (.unary .deref (.reg 942))
  | 942 => .unary .shared (.reg 427)
  | 943 => .unary .shared (.unary .deref (.reg 944))
  | 944 => .unary .deref (.reg 945)
  | 945 => .unary .shared (.unary .deref (.reg 946))
  | 946 => .unary .shared (.field 10 (.unary .deref (.reg 5)))
  | 947 => .field 5 (.unary .deref (.reg 8))
  | 948 => .unary .shared (.unary .deref (.reg 949))
  | 949 => .unary .deref (.reg 950)
  | 950 => .unary .shared (.unary .deref (.reg 951))
  | 951 => .unary .shared (.reg 921)
  | 952 => .reg 179
  | 953 => .reg 307
  | 954 => .reg 193
  | 955 => .reg 312
  | 966 => .reg 285
  | 995 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]
  | 996 => .unary .shared (.reg 995)
  | 997 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]
  | 998 => .unary .shared (.reg 997)
  | 999 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]
  | 1000 => .unary .shared (.reg 999)
  | 1001 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]
  | 1002 => .unary .shared (.reg 1001)
  | 1003 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]
  | 1004 => .unary .shared (.reg 1003)
  | 1005 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]
  | 1006 => .unary .shared (.reg 1005)
  | 1007 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]
  | 1008 => .unary .shared (.reg 1007)
  | 1009 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]
  | 1010 => .unary .shared (.reg 1009)
  | 1011 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]
  | 1012 => .unary .shared (.reg 1011)
  | 1013 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]
  | 1014 => .unary .shared (.reg 1013)
  | 1015 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]
  | 1016 => .unary .shared (.reg 1015)
  | 1017 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]
  | 1018 => .unary .shared (.reg 1017)
  | 1019 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]
  | 1020 => .unary .shared (.reg 1019)
  | 1021 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]
  | 1022 => .unary .shared (.reg 1021)
  | 1023 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 1024 => .unary .shared (.reg 1023)
  | 1025 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 1026 => .unary .shared (.reg 1025)
  | 1027 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 1028 => .unary .shared (.reg 1027)
  | _ => .opaque
def arguments : Nat → List Term
  | 90 => [.reg 67,.reg 68,.reg 72,.reg 76]
  | 192 => [.reg 140]
  | 206 => [.flag true,.reg 144,.reg 146,.reg 147,.reg 151,.reg 155,.opaque]
  | 216 => [.opaque,.reg 166,.opaque]
  | 224 => [.opaque,.reg 181]
  | 234 => [.opaque,.reg 188,.reg 191]
  | 240 => [.opaque,.reg 195]
  | 248 => [.opaque,.reg 230,.reg 233]
  | 268 => [.opaque,.reg 219,.opaque]
  | 270 => [.opaque,.reg 214]
  | 292 => [.opaque,.reg 287]
  | 308 => [.opaque,.reg 292,.opaque]
  | 326 => [.opaque,.reg 302,.opaque]
  | 332 => [.opaque,.reg 262,.opaque]
  | 338 => [.opaque,.reg 309]
  | 342 => [.opaque,.reg 314]
  | 350 => [.opaque,.reg 276,.opaque]
  | 380 => [.opaque,.reg 333]
  | 386 => [.reg 337,.reg 338,.reg 342,.reg 346,.reg 350,.reg 351,.reg 352,.reg 354,.reg 355,.opaque]
  | 390 => [.reg 374]
  | 396 => [.opaque,.reg 382,.reg 386,.reg 387,.size 0]
  | 406 => [.reg 393,.reg 394,.reg 395]
  | 446 => [.reg 430,.reg 434,.reg 438,.reg 439,.opaque,.opaque,.reg 449,.opaque]
  | 456 => [.opaque,.reg 457,.reg 460]
  | 464 => [.opaque,.reg 465,.reg 466]
  | 492 => [.opaque,.opaque,.opaque]
  | 522 => [.reg 873,.opaque,.opaque,.opaque,.opaque,.opaque,.reg 888,.opaque]
  | 532 => [.opaque,.opaque]
  | 533 => [.opaque,.opaque]
  | 568 => [.reg 900,.opaque,.opaque,.opaque,.opaque,.reg 911,.reg 915,.reg 919]
  | 600 => [.reg 924,.opaque]
  | 710 => [.opaque,.opaque,.opaque,.opaque,.opaque]
  | 720 => [.reg 941,.reg 943,.reg 947,.reg 948,.reg 952,.reg 953,.reg 954,.reg 955,.opaque,.opaque,.opaque]
  | 726 => [.reg 567,.opaque,.opaque]
  | 820 => [.opaque,.reg 626,.opaque]
  | 834 => [.opaque,.reg 636]
  | 894 => [.unary .result (.reg 0)]
  | 956 => [.unary .result (.reg 0)]
  | 958 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | 6 => .reg 14
  | 138 => .reg 283
  | 151 => .reg 288
  | 161 => .reg 298
  | 253 => .reg 509
  | 258 => .reg 511
  | 287 => .reg 899
  | 362 => .reg 573
  | 367 => .reg 940
  | _ => .opaque
def equations : Equations := ⟨8,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end helper70

namespace commitRoots
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 21 => .reg 1
  | 22 => .unary .shared (.unary .deref (.reg 2))
  | 32 => .unary .shared (.unary .deref (.reg 2))
  | _ => .opaque
def arguments : Nat → List Term
  | 22 => []
  | 34 => [.reg 22,.opaque,.opaque,.opaque]
  | 36 => [.reg 32,.opaque,.opaque,.opaque]
  | 52 => []
  | _ => []
def observations : Nat → Term
  | 13 => .reg 21
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end commitRoots

namespace quadraticSteps
def definitions : Nat → Term
  | 32 => .unary .slice (.reg 33)
  | 33 => .unary .shared (.unary .deref (.reg 34))
  | 34 => .reg 58
  | 45 => .unary .slice (.reg 46)
  | 46 => .unary .shared (.unary .deref (.reg 47))
  | 47 => .reg 60
  | 57 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 58 => .unary .shared (.reg 57)
  | 59 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]
  | 60 => .unary .shared (.reg 59)
  | _ => .opaque
def arguments : Nat → List Term
  | 6 => []
  | 30 => []
  | 42 => [.opaque,.reg 32,.opaque]
  | 44 => []
  | 46 => [.opaque,.reg 45]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end quadraticSteps

namespace helper73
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

end helper73

namespace proofOfWork
def definitions : Nat → Term
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .reg 2
  | 6 => .binary .unequal (.reg 7) (.size 0)
  | 7 => .reg 3
  | 13 => .unary .slice (.reg 14)
  | 14 => .unary .shared (.unary .deref (.reg 15))
  | 15 => .reg 54
  | 22 => .unary .slice (.reg 23)
  | 23 => .unary .shared (.unary .deref (.reg 24))
  | 24 => .named "pcs::whir::WHIR_POW_DOMAIN_TAG"
  | 47 => .unary .slice (.reg 48)
  | 48 => .unary .shared (.unary .deref (.reg 49))
  | 49 => .reg 56
  | 50 => .unary .shared (.unary .deref (.reg 51))
  | 51 => .unary .shared (.reg 3)
  | 53 => .bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]
  | 54 => .unary .shared (.reg 53)
  | 55 => .bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]
  | 56 => .unary .shared (.reg 55)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.opaque,.reg 13,.opaque]
  | 12 => []
  | 14 => []
  | 18 => [.opaque,.reg 22]
  | 22 => [.opaque,.opaque]
  | 30 => [.opaque,.opaque]
  | 32 => [.opaque]
  | 40 => [.opaque,.reg 47,.reg 50]
  | 46 => []
  | 48 => []
  | _ => []
def observations : Nat → Term
  | 2 => .reg 6
  | 26 => .reg 5
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end proofOfWork

namespace indices
def definitions : Nat → Term
  | 4 => .flag false
  | 14 => .unary .slice (.reg 15)
  | 15 => .unary .shared (.unary .deref (.reg 16))
  | 16 => .reg 83
  | 82 => .bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]
  | 83 => .unary .shared (.reg 82)
  | _ => .opaque
def arguments : Nat → List Term
  | 20 => [.opaque,.reg 14,.opaque]
  | 68 => []
  | _ => []
def observations : Nat → Term
  | 36 => .reg 4
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end indices

namespace extensionPath
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 6 => .arg 5
  | 7 => .arg 6
  | 11 => .unary .discriminant (.unary .deref (.reg 7))
  | 37 => .unary .shared (.unary .deref (.reg 1))
  | 38 => .reg 2
  | 51 => .ret 1
  | 52 => .unary .shared (.unary .deref (.reg 3))
  | 53 => .reg 4
  | 54 => .unary .shared (.unary .deref (.reg 6))
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => []
  | 18 => []
  | 62 => [.reg 52,.reg 53,.reg 54,.opaque,.opaque]
  | 64 => [.reg 37,.reg 38,.opaque,.opaque]
  | 78 => []
  | _ => []
def observations : Nat → Term
  | 35 => .reg 51
  | 41 => .reg 11
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end extensionPath

namespace tablePaths
def definitions : Nat → Term
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .unary .range (.reg 6)
  | 6 => .binary .pair (.size 0) (.reg 7)
  | 7 => .unary .length (.reg 8)
  | 8 => .unary .shared (.unary .deref (.reg 14))
  | 9 => .binary .prepend (.reg 10) (.binary .prepend (.reg 11) (.binary .pair (.reg 12) (.reg 13)))
  | 10 => .unary .shared (.unary .deref (.reg 1))
  | 11 => .unary .shared (.unary .deref (.reg 2))
  | 12 => .unary .shared (.reg 3)
  | 13 => .unary .shared (.reg 4)
  | 14 => .field 2 (.unary .deref (.reg 1))
  | _ => .opaque
def arguments : Nat → List Term
  | 8 => [.reg 5,.reg 9]
  | 9 => [.reg 9,.opaque]
  | 12 => []
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨6,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end tablePaths

namespace liftContext
def definitions : Nat → Term
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .unary .shared (.unary .deref (.reg 3))
  | 3 => .unary .shared (.reg 4)
  | 4 => .binary .prepend (.reg 10) (.binary .prepend (.reg 5) (.binary .pair (.size 6) (.reg 8)))
  | 5 => .bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]
  | 8 => .reg 1
  | 9 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]
  | 10 => .unary .shared (.reg 9)
  | _ => .opaque
def arguments : Nat → List Term
  | 4 => [.reg 2]
  | 14 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨5,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end liftContext

namespace extensionCoin
def definitions : Nat → Term
  | 0 => .ret 1
  | 2 => .arg 1
  | 4 => .reg 2
  | _ => .opaque
def arguments : Nat → List Term
  | 0 => [.opaque,.reg 4]
  | 4 => [.unary .result (.reg 0)]
  | _ => []
def observations : Nat → Term
  | _ => .opaque
def equations : Equations := ⟨2,definitions,arguments,observations⟩

theorem recovered : HayateRustLocals.checked equations blocks = true :=
  by decide +kernel

end extensionCoin


end FormalProof4FHE.HasteBoots.HayateRustSource
