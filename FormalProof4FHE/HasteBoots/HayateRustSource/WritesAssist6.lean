module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist6
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace internalNode
def writes : Nat → Nat → Option Term
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end internalNode

namespace helper97
def writes : Nat → Nat → Option Term
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper97

namespace helper98
def writes : Nat → Nat → Option Term
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper98

namespace helper99
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 11 => some (.field 0 (.reg 2)) -- _3
    | 12 => some (.field 1 (.reg 2)) -- _4
    | 15 => some (.field 0 (.unary .deref (.reg 1))) -- _72
    | 16 => some (.unary .discriminant (.unary .deref (.reg 72))) -- _6
    | _ => none
  | 22 => fun
    | 6 => some (.reg 4) -- _61
    | 8 => some (.unary .shared (.unary .deref (.reg 3))) -- _62
    | _ => none
  | 25 => fun
    | 5 => some (.ret 1) -- _58
    | _ => none
  | 37 => fun
    | 6 => some (.field 1 (.unary .deref (.reg 1))) -- _75
    | 7 => some (.unary .shared (.unary .deref (.reg 75))) -- _52
    | 8 => some (.unary .shared (.unary .deref (.reg 52))) -- _51
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 1 (.arg 1)
  | 6 => .field 0 (.arg 0)
  | 51 => .field 1 (.arg 0)
  | 52 => .field 1 (.arg 0)
  | 58 => .ret 1
  | 61 => .field 1 (.arg 1)
  | 62 => .field 0 (.arg 1)
  | 72 => .field 0 (.arg 0)
  | 75 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper99

namespace helper100
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 30 => some (.field 0 (.reg 2)) -- _3
    | 34 => some (.field 1 (.reg 3)) -- _154
    | 35 => some (.unary .shared (.field 0 (.unary .deref (.reg 154)))) -- _5
    | 37 => some (.field 1 (.reg 3)) -- _155
    | 38 => some (.unary .shared (.field 1 (.unary .deref (.reg 155)))) -- _6
    | _ => none
  | 14 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 6))) -- _29
    | 4 => some (.unary .length (.reg 29)) -- _28
    | _ => none
  | 51 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 5))) -- _137
    | 4 => some (.field 5 (.unary .deref (.reg 1))) -- _175
    | 5 => some (.unary .deref (.reg 175)) -- _138
    | 10 => some (.field 1 (.unary .deref (.reg 1))) -- _176
    | 11 => some (.unary .shared (.unary .deref (.reg 176))) -- _142
    | 12 => some (.unary .shared (.unary .deref (.reg 142))) -- _141
    | 13 => some (.unary .deref (.reg 141)) -- _140
    | _ => none
  | 54 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 140))) -- _139
    | _ => none
  | 56 => fun
    | 6 => some (.field 4 (.unary .deref (.reg 1))) -- _165
    | 7 => some (.unary .shared (.unary .deref (.reg 165))) -- _65
    | 8 => some (.unary .shared (.unary .deref (.reg 65))) -- _64
    | _ => none
  | 64 => fun
    | 2 => some (.ret 2) -- _136
    | _ => none
  | 76 => fun
    | 6 => some (.field 4 (.unary .deref (.reg 1))) -- _172
    | 7 => some (.unary .shared (.unary .deref (.reg 172))) -- _130
    | 8 => some (.unary .shared (.unary .deref (.reg 130))) -- _129
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 5 => .field 0 (.field 1 (.field 0 (.arg 1)))
  | 6 => .field 1 (.field 1 (.field 0 (.arg 1)))
  | 28 => .length (.field 1 (.field 1 (.field 0 (.arg 1))))
  | 29 => .field 1 (.field 1 (.field 0 (.arg 1)))
  | 64 => .field 4 (.arg 0)
  | 65 => .field 4 (.arg 0)
  | 129 => .field 4 (.arg 0)
  | 130 => .field 4 (.arg 0)
  | 136 => .ret 2
  | 137 => .field 0 (.field 1 (.field 0 (.arg 1)))
  | 138 => .field 5 (.arg 0)
  | 139 => .field 1 (.arg 0)
  | 140 => .field 1 (.arg 0)
  | 141 => .field 1 (.arg 0)
  | 142 => .field 1 (.arg 0)
  | 154 => .field 1 (.field 0 (.arg 1))
  | 155 => .field 1 (.field 0 (.arg 1))
  | 165 => .field 4 (.arg 0)
  | 172 => .field 4 (.arg 0)
  | 175 => .field 5 (.arg 0)
  | 176 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper100

namespace helper101
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 16 => some (.unary .shared (.unary .deref (.reg 2))) -- _10
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 10 => .arg 1
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper101

namespace helper102
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 57 => some (.field 0 (.reg 2)) -- _3
    | 58 => some (.field 1 (.reg 2)) -- _4
    | 59 => some (.field 2 (.reg 2)) -- _5
    | 60 => some (.field 3 (.reg 2)) -- _6
    | 62 => some (.field 5 (.reg 2)) -- _8
    | 63 => some (.field 6 (.reg 2)) -- _9
    | 64 => some (.field 7 (.reg 2)) -- _10
    | 70 => some (.field 0 (.unary .deref (.reg 9))) -- _11
    | _ => none
  | 2 => fun
    | 8 => some (.bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]) -- _484
    | 10 => some (.unary .shared (.reg 484)) -- _485
    | 11 => some (.reg 485) -- _19
    | 12 => some (.unary .shared (.unary .deref (.reg 19))) -- _18
    | 13 => some (.unary .slice (.reg 18)) -- _17
    | _ => none
  | 5 => fun
    | 8 => some (.bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]) -- _486
    | 10 => some (.unary .shared (.reg 486)) -- _487
    | 11 => some (.reg 487) -- _30
    | 12 => some (.unary .shared (.unary .deref (.reg 30))) -- _29
    | 13 => some (.unary .slice (.reg 29)) -- _28
    | 15 => some (.ret 2) -- _26
    | _ => none
  | 19 => fun
    | 8 => some (.bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]) -- _488
    | 10 => some (.unary .shared (.reg 488)) -- _489
    | 11 => some (.reg 489) -- _91
    | 12 => some (.unary .shared (.unary .deref (.reg 91))) -- _90
    | 13 => some (.unary .slice (.reg 90)) -- _89
    | _ => none
  | 25 => fun
    | 6 => some (.field 7 (.unary .deref (.reg 8))) -- _101
    | 8 => some (.field 6 (.unary .deref (.reg 4))) -- _102
    | _ => none
  | 38 => fun
    | 11 => some (.bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]) -- _490
    | 13 => some (.unary .shared (.reg 490)) -- _491
    | 14 => some (.reg 491) -- _65
    | 15 => some (.unary .shared (.unary .deref (.reg 65))) -- _64
    | 16 => some (.unary .slice (.reg 64)) -- _63
    | _ => none
  | 47 => fun
    | 10 => some (.ret 6) -- _132
    | _ => none
  | 49 => fun
    | 8 => some (.bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]) -- _492
    | 10 => some (.unary .shared (.reg 492)) -- _493
    | 11 => some (.reg 493) -- _79
    | 12 => some (.unary .shared (.unary .deref (.reg 79))) -- _78
    | 13 => some (.unary .slice (.reg 78)) -- _77
    | _ => none
  | 50 => fun
    | 8 => some (.bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]) -- _494
    | 10 => some (.unary .shared (.reg 494)) -- _495
    | 11 => some (.reg 495) -- _140
    | 12 => some (.unary .shared (.unary .deref (.reg 140))) -- _139
    | 13 => some (.unary .slice (.reg 139)) -- _138
    | 15 => some (.ret 8) -- _136
    | _ => none
  | 56 => fun
    | 6 => some (.reg 3) -- _149
    | _ => none
  | 57 => fun
    | 2 => some (.unary .shared (.field 4 (.unary .deref (.reg 4)))) -- _151
    | _ => none
  | 58 => fun
    | 4 => some (.field 0 (.unary .deref (.reg 11))) -- _464
    | 5 => some (.unary .shared (.unary .deref (.reg 464))) -- _299
    | _ => none
  | 65 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 11))) -- _155
    | _ => none
  | 66 => fun
    | 3 => some (.unary .shared (.field 4 (.unary .deref (.reg 4)))) -- _315
    | 4 => some (.unary .shared (.unary .deref (.reg 315))) -- _314
    | _ => none
  | 79 => fun
    | 2 => some (.field 1 (.unary .deref (.reg 9))) -- _457
    | 3 => some (.unary .discriminant (.unary .deref (.reg 457))) -- _166
    | _ => none
  | 81 => fun
    | 2 => some (.reg 3) -- _326
    | 4 => some (.unary .shared (.unary .deref (.reg 11))) -- _327
    | 6 => some (.field 1 (.unary .deref (.reg 9))) -- _465
    | 7 => some (.unary .shared (.unary .deref (.reg 465))) -- _328
    | 9 => some (.field 2 (.unary .deref (.reg 9))) -- _466
    | 10 => some (.unary .shared (.unary .deref (.reg 466))) -- _329
    | _ => none
  | 86 => fun
    | 3 => some (.unary .shared (.field 4 (.unary .deref (.reg 4)))) -- _335
    | 4 => some (.unary .shared (.unary .deref (.reg 335))) -- _334
    | 13 => some (.unary .shared (.field 1 (.reg 10))) -- _341
    | 14 => some (.unary .shared (.unary .deref (.reg 341))) -- _340
    | 15 => some (.unary .deref (.reg 340)) -- _339
    | _ => none
  | 88 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 339))) -- _338
    | 36 => some (.ret 16) -- _325
    | _ => none
  | 90 => fun
    | 3 => some (.unary .shared (.reg 10)) -- _360
    | 4 => some (.unary .shared (.unary .deref (.reg 360))) -- _359
    | 6 => some (.reg 26) -- _361
    | 8 => some (.field 1 (.unary .deref (.reg 4))) -- _362
    | 10 => some (.reg 136) -- _363
    | 15 => some (.unary .shared (.reg 132)) -- _367
    | 16 => some (.unary .shared (.unary .deref (.reg 367))) -- _366
    | 17 => some (.unary .deref (.reg 366)) -- _365
    | _ => none
  | 94 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 365))) -- _364
    | _ => none
  | 98 => fun
    | 5 => some (.unary .shared (.reg 325)) -- _375
    | 6 => some (.unary .shared (.unary .deref (.reg 375))) -- _374
    | 7 => some (.unary .deref (.reg 374)) -- _373
    | _ => none
  | 100 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 373))) -- _372
    | 8 => some (.field 0 (.unary .deref (.reg 8))) -- _379
    | 12 => some (.reg 6) -- _381
    | _ => none
  | 106 => fun
    | 2 => some (.ret 17) -- _358
    | _ => none
  | 108 => fun
    | 1 => some (.field 0 (.reg 358)) -- _356
    | 4 => some (.field 1 (.reg 358)) -- _357
    | 15 => some (.unary .shared (.field 5 (.unary .deref (.reg 4)))) -- _397
    | 16 => some (.unary .shared (.unary .deref (.reg 397))) -- _396
    | 17 => some (.unary .deref (.reg 396)) -- _395
    | _ => none
  | 111 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 395))) -- _394
    | 5 => some (.unary .shared (.field 3 (.unary .deref (.reg 4)))) -- _401
    | 6 => some (.unary .shared (.unary .deref (.reg 401))) -- _400
    | 7 => some (.unary .deref (.reg 400)) -- _399
    | _ => none
  | 114 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 399))) -- _398
    | 2 => some (.reg 356) -- _402
    | 4 => some (.reg 5) -- _403
    | 6 => some (.reg 3) -- _404
    | 8 => some (.reg 6) -- _405
    | _ => none
  | 120 => fun
    | 1 => some (.ret 11) -- _392
    | _ => none
  | 123 => fun
    | 0 => some (.unary .branch (.reg 392)) -- _391
    | _ => none
  | 124 => fun
    | 5 => some (.ret 12) -- _207
    | _ => none
  | 131 => fun
    | 1 => some (.unary .payload (.reg 391)) -- _417
    | 3 => some (.reg 417) -- _390
    | _ => none
  | 137 => fun
    | 3 => some (.reg 10) -- _419
    | 6 => some (.reg 357) -- _420
    | 9 => some (.reg 390) -- _421
    | 11 => some (.ret 18) -- _418
    | _ => none
  | 147 => fun
    | 2 => some (.unary .shared (.field 4 (.reg 418))) -- _427
    | _ => none
  | 162 => fun
    | 1 => some (.reg 418) -- _448
    | 2 => some (.unary .ok (.reg 448)) -- _0
    | _ => none
  | 167 => fun
    | 8 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]) -- _496
    | 10 => some (.unary .shared (.reg 496)) -- _497
    | 11 => some (.reg 497) -- _262
    | 12 => some (.unary .shared (.unary .deref (.reg 262))) -- _261
    | 13 => some (.unary .slice (.reg 261)) -- _260
    | _ => none
  | 171 => fun
    | 8 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]) -- _498
    | 10 => some (.unary .shared (.reg 498)) -- _499
    | 11 => some (.reg 499) -- _272
    | 12 => some (.unary .shared (.unary .deref (.reg 272))) -- _271
    | 13 => some (.unary .slice (.reg 271)) -- _270
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 18
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 1 (.arg 1)
  | 5 => .field 2 (.arg 1)
  | 6 => .field 3 (.arg 1)
  | 8 => .field 5 (.arg 1)
  | 9 => .field 6 (.arg 1)
  | 10 => .field 7 (.arg 1)
  | 11 => .field 0 (.field 6 (.arg 1))
  | 17 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 18 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 19 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 26 => .ret 2
  | 28 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 29 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 30 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 63 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 64 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 65 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 77 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 78 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 79 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 89 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 90 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 91 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 101 => .field 7 (.field 5 (.arg 1))
  | 102 => .field 6 (.field 1 (.arg 1))
  | 132 => .ret 6
  | 136 => .ret 8
  | 138 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 139 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 140 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 149 => .field 0 (.arg 1)
  | 151 => .field 4 (.field 1 (.arg 1))
  | 155 => .field 0 (.field 6 (.arg 1))
  | 166 => .field 1 (.field 6 (.arg 1))
  | 207 => .ret 12
  | 260 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 261 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 262 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 270 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 271 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 272 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 299 => .field 0 (.field 0 (.field 6 (.arg 1)))
  | 314 => .field 4 (.field 1 (.arg 1))
  | 315 => .field 4 (.field 1 (.arg 1))
  | 325 => .ret 16
  | 326 => .field 0 (.arg 1)
  | 327 => .field 0 (.field 6 (.arg 1))
  | 328 => .field 1 (.field 6 (.arg 1))
  | 329 => .field 2 (.field 6 (.arg 1))
  | 334 => .field 4 (.field 1 (.arg 1))
  | 335 => .field 4 (.field 1 (.arg 1))
  | 338 => .field 1 (.field 7 (.arg 1))
  | 339 => .field 1 (.field 7 (.arg 1))
  | 340 => .field 1 (.field 7 (.arg 1))
  | 341 => .field 1 (.field 7 (.arg 1))
  | 356 => .field 0 (.ret 17)
  | 357 => .field 1 (.ret 17)
  | 358 => .ret 17
  | 359 => .field 7 (.arg 1)
  | 360 => .field 7 (.arg 1)
  | 361 => .ret 2
  | 362 => .field 1 (.field 1 (.arg 1))
  | 363 => .ret 8
  | 364 => .ret 6
  | 365 => .ret 6
  | 366 => .ret 6
  | 367 => .ret 6
  | 372 => .ret 16
  | 373 => .ret 16
  | 374 => .ret 16
  | 375 => .ret 16
  | 379 => .field 0 (.field 5 (.arg 1))
  | 381 => .field 3 (.arg 1)
  | 390 => .ret 11
  | 391 => .ret 11
  | 392 => .ret 11
  | 394 => .field 5 (.field 1 (.arg 1))
  | 395 => .field 5 (.field 1 (.arg 1))
  | 396 => .field 5 (.field 1 (.arg 1))
  | 397 => .field 5 (.field 1 (.arg 1))
  | 398 => .field 3 (.field 1 (.arg 1))
  | 399 => .field 3 (.field 1 (.arg 1))
  | 400 => .field 3 (.field 1 (.arg 1))
  | 401 => .field 3 (.field 1 (.arg 1))
  | 402 => .field 0 (.ret 17)
  | 403 => .field 2 (.arg 1)
  | 404 => .field 0 (.arg 1)
  | 405 => .field 3 (.arg 1)
  | 417 => .ret 11
  | 418 => .ret 18
  | 419 => .field 7 (.arg 1)
  | 420 => .field 1 (.ret 17)
  | 421 => .ret 11
  | 427 => .field 4 (.ret 18)
  | 448 => .ret 18
  | 457 => .field 1 (.field 6 (.arg 1))
  | 464 => .field 0 (.field 0 (.field 6 (.arg 1)))
  | 465 => .field 1 (.field 6 (.arg 1))
  | 466 => .field 2 (.field 6 (.arg 1))
  | 484 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 485 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 486 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 487 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 488 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 489 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 490 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 491 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 492 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 493 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 494 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 495 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 496 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 497 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 498 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 499 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper102

namespace helper103
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 30 => some (.field 0 (.reg 2)) -- _3
    | 34 => some (.field 1 (.reg 3)) -- _154
    | 35 => some (.unary .shared (.field 0 (.unary .deref (.reg 154)))) -- _5
    | 37 => some (.field 1 (.reg 3)) -- _155
    | 38 => some (.unary .shared (.field 1 (.unary .deref (.reg 155)))) -- _6
    | _ => none
  | 14 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 6))) -- _29
    | 4 => some (.unary .length (.reg 29)) -- _28
    | _ => none
  | 51 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 5))) -- _137
    | 4 => some (.field 5 (.unary .deref (.reg 1))) -- _175
    | 5 => some (.unary .deref (.reg 175)) -- _138
    | 10 => some (.field 1 (.unary .deref (.reg 1))) -- _176
    | 11 => some (.unary .shared (.unary .deref (.reg 176))) -- _142
    | 12 => some (.unary .shared (.unary .deref (.reg 142))) -- _141
    | 13 => some (.unary .deref (.reg 141)) -- _140
    | _ => none
  | 54 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 140))) -- _139
    | _ => none
  | 56 => fun
    | 6 => some (.field 4 (.unary .deref (.reg 1))) -- _165
    | 7 => some (.unary .shared (.unary .deref (.reg 165))) -- _65
    | 8 => some (.unary .shared (.unary .deref (.reg 65))) -- _64
    | _ => none
  | 64 => fun
    | 2 => some (.ret 2) -- _136
    | _ => none
  | 76 => fun
    | 6 => some (.field 4 (.unary .deref (.reg 1))) -- _172
    | 7 => some (.unary .shared (.unary .deref (.reg 172))) -- _130
    | 8 => some (.unary .shared (.unary .deref (.reg 130))) -- _129
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 5 => .field 0 (.field 1 (.field 0 (.arg 1)))
  | 6 => .field 1 (.field 1 (.field 0 (.arg 1)))
  | 28 => .length (.field 1 (.field 1 (.field 0 (.arg 1))))
  | 29 => .field 1 (.field 1 (.field 0 (.arg 1)))
  | 64 => .field 4 (.arg 0)
  | 65 => .field 4 (.arg 0)
  | 129 => .field 4 (.arg 0)
  | 130 => .field 4 (.arg 0)
  | 136 => .ret 2
  | 137 => .field 0 (.field 1 (.field 0 (.arg 1)))
  | 138 => .field 5 (.arg 0)
  | 139 => .field 1 (.arg 0)
  | 140 => .field 1 (.arg 0)
  | 141 => .field 1 (.arg 0)
  | 142 => .field 1 (.arg 0)
  | 154 => .field 1 (.field 0 (.arg 1))
  | 155 => .field 1 (.field 0 (.arg 1))
  | 165 => .field 4 (.arg 0)
  | 172 => .field 4 (.arg 0)
  | 175 => .field 5 (.arg 0)
  | 176 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper103

namespace helper104
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 14 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | 15 => some (.unary .length (.reg 6)) -- _5
    | _ => none
  | 3 => fun
    | 1 => some (.unary .shared (.unary .deref (.reg 1))) -- _7
    | 3 => some (.reg 2) -- _8
    | _ => none
  | 18 => fun
    | 1 => some (.named "algebra::goldilocks::impl::FIXED_LE_BYTES") -- _20
    | 2 => some (.unary .discriminant (.reg 20)) -- _21
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .length (.arg 2)
  | 6 => .arg 2
  | 7 => .arg 0
  | 8 => .arg 1
  | 20 => .named "algebra::goldilocks::impl::FIXED_LE_BYTES"
  | 21 => .named "algebra::goldilocks::impl::FIXED_LE_BYTES"
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper104

namespace helper105
def writes : Nat → Nat → Option Term
  | 3 => fun
    | 1 => some (.unary .shared (.reg 5)) -- _11
    | _ => none
  | 5 => fun
    | 1 => some (.unary .shared (.reg 6)) -- _20
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[5, 6],writes,arguments,observations⟩
def proposed : File
  | 5 => .arg 4
  | 6 => .arg 5
  | 11 => .arg 4
  | 20 => .arg 5
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper105

namespace helper106
def writes : Nat → Nat → Option Term
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper106

namespace extensionFixed
def writes : Nat → Nat → Option Term
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end extensionFixed

namespace tableCallback
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 6 => some (.field 0 (.reg 2)) -- _3
    | 8 => some (.field 0 (.unary .deref (.reg 1))) -- _9
    | 9 => some (.unary .shared (.unary .deref (.reg 9))) -- _4
    | 11 => some (.field 1 (.unary .deref (.reg 1))) -- _10
    | 12 => some (.unary .shared (.unary .deref (.reg 10))) -- _5
    | 14 => some (.field 2 (.unary .deref (.reg 1))) -- _11
    | 15 => some (.unary .deref (.reg 11)) -- _6
    | 17 => some (.field 3 (.unary .deref (.reg 1))) -- _12
    | 18 => some (.unary .deref (.reg 12)) -- _7
    | 20 => some (.reg 3) -- _8
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 0 (.arg 0)
  | 5 => .field 1 (.arg 0)
  | 6 => .field 2 (.arg 0)
  | 7 => .field 3 (.arg 0)
  | 8 => .field 0 (.arg 1)
  | 9 => .field 0 (.arg 0)
  | 10 => .field 1 (.arg 0)
  | 11 => .field 2 (.arg 0)
  | 12 => .field 3 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end tableCallback

namespace helper109
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 11 => some (.field 0 (.reg 2)) -- _3
    | 12 => some (.field 1 (.reg 2)) -- _4
    | 15 => some (.field 0 (.unary .deref (.reg 1))) -- _72
    | 16 => some (.unary .discriminant (.unary .deref (.reg 72))) -- _6
    | _ => none
  | 22 => fun
    | 6 => some (.reg 4) -- _61
    | 8 => some (.unary .shared (.unary .deref (.reg 3))) -- _62
    | _ => none
  | 25 => fun
    | 5 => some (.ret 1) -- _58
    | _ => none
  | 37 => fun
    | 6 => some (.field 1 (.unary .deref (.reg 1))) -- _75
    | 7 => some (.unary .shared (.unary .deref (.reg 75))) -- _52
    | 8 => some (.unary .shared (.unary .deref (.reg 52))) -- _51
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 1 (.arg 1)
  | 6 => .field 0 (.arg 0)
  | 51 => .field 1 (.arg 0)
  | 52 => .field 1 (.arg 0)
  | 58 => .ret 1
  | 61 => .field 1 (.arg 1)
  | 62 => .field 0 (.arg 1)
  | 72 => .field 0 (.arg 0)
  | 75 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper109

namespace helper110
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 47 => some (.field 0 (.reg 2)) -- _3
    | 48 => some (.field 1 (.reg 2)) -- _4
    | 49 => some (.field 2 (.reg 2)) -- _5
    | 50 => some (.field 3 (.reg 2)) -- _6
    | 52 => some (.field 5 (.reg 2)) -- _8
    | 53 => some (.field 6 (.reg 2)) -- _9
    | 54 => some (.field 7 (.reg 2)) -- _10
    | 60 => some (.field 0 (.unary .deref (.reg 9))) -- _11
    | _ => none
  | 2 => fun
    | 8 => some (.bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]) -- _361
    | 10 => some (.unary .shared (.reg 361)) -- _362
    | 11 => some (.reg 362) -- _19
    | 12 => some (.unary .shared (.unary .deref (.reg 19))) -- _18
    | 13 => some (.unary .slice (.reg 18)) -- _17
    | _ => none
  | 5 => fun
    | 8 => some (.bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]) -- _363
    | 10 => some (.unary .shared (.reg 363)) -- _364
    | 11 => some (.reg 364) -- _30
    | 12 => some (.unary .shared (.unary .deref (.reg 30))) -- _29
    | 13 => some (.unary .slice (.reg 29)) -- _28
    | 15 => some (.ret 2) -- _26
    | _ => none
  | 19 => fun
    | 8 => some (.bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]) -- _365
    | 10 => some (.unary .shared (.reg 365)) -- _366
    | 11 => some (.reg 366) -- _91
    | 12 => some (.unary .shared (.unary .deref (.reg 91))) -- _90
    | 13 => some (.unary .slice (.reg 90)) -- _89
    | _ => none
  | 25 => fun
    | 6 => some (.field 7 (.unary .deref (.reg 8))) -- _101
    | 8 => some (.field 6 (.unary .deref (.reg 4))) -- _102
    | _ => none
  | 38 => fun
    | 11 => some (.bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]) -- _367
    | 13 => some (.unary .shared (.reg 367)) -- _368
    | 14 => some (.reg 368) -- _65
    | 15 => some (.unary .shared (.unary .deref (.reg 65))) -- _64
    | 16 => some (.unary .slice (.reg 64)) -- _63
    | _ => none
  | 47 => fun
    | 10 => some (.ret 6) -- _132
    | _ => none
  | 49 => fun
    | 8 => some (.bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]) -- _369
    | 10 => some (.unary .shared (.reg 369)) -- _370
    | 11 => some (.reg 370) -- _79
    | 12 => some (.unary .shared (.unary .deref (.reg 79))) -- _78
    | 13 => some (.unary .slice (.reg 78)) -- _77
    | _ => none
  | 50 => fun
    | 8 => some (.bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]) -- _371
    | 10 => some (.unary .shared (.reg 371)) -- _372
    | 11 => some (.reg 372) -- _140
    | 12 => some (.unary .shared (.unary .deref (.reg 140))) -- _139
    | 13 => some (.unary .slice (.reg 139)) -- _138
    | 15 => some (.ret 8) -- _136
    | _ => none
  | 56 => fun
    | 6 => some (.reg 3) -- _149
    | _ => none
  | 57 => fun
    | 2 => some (.unary .shared (.field 4 (.unary .deref (.reg 4)))) -- _151
    | _ => none
  | 58 => fun
    | 4 => some (.field 0 (.unary .deref (.reg 11))) -- _342
    | 5 => some (.unary .shared (.unary .deref (.reg 342))) -- _185
    | _ => none
  | 65 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 11))) -- _155
    | _ => none
  | 66 => fun
    | 3 => some (.unary .shared (.field 4 (.unary .deref (.reg 4)))) -- _201
    | 4 => some (.unary .shared (.unary .deref (.reg 201))) -- _200
    | _ => none
  | 79 => fun
    | 4 => some (.field 1 (.unary .deref (.reg 9))) -- _340
    | 5 => some (.unary .shared (.unary .deref (.reg 340))) -- _167
    | _ => none
  | 81 => fun
    | 2 => some (.reg 3) -- _212
    | 4 => some (.unary .shared (.unary .deref (.reg 11))) -- _213
    | 6 => some (.field 1 (.unary .deref (.reg 9))) -- _343
    | 7 => some (.unary .shared (.unary .deref (.reg 343))) -- _214
    | 9 => some (.field 2 (.unary .deref (.reg 9))) -- _344
    | 10 => some (.unary .shared (.unary .deref (.reg 344))) -- _215
    | _ => none
  | 86 => fun
    | 3 => some (.unary .shared (.field 4 (.unary .deref (.reg 4)))) -- _221
    | 4 => some (.unary .shared (.unary .deref (.reg 221))) -- _220
    | 13 => some (.unary .shared (.field 1 (.reg 10))) -- _227
    | 14 => some (.unary .shared (.unary .deref (.reg 227))) -- _226
    | 15 => some (.unary .deref (.reg 226)) -- _225
    | _ => none
  | 89 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 225))) -- _224
    | 29 => some (.ret 13) -- _211
    | _ => none
  | 92 => fun
    | 3 => some (.unary .shared (.reg 10)) -- _243
    | 4 => some (.unary .shared (.unary .deref (.reg 243))) -- _242
    | 6 => some (.reg 26) -- _244
    | 8 => some (.field 1 (.unary .deref (.reg 4))) -- _245
    | 10 => some (.reg 136) -- _246
    | 15 => some (.unary .shared (.reg 132)) -- _250
    | 16 => some (.unary .shared (.unary .deref (.reg 250))) -- _249
    | 17 => some (.unary .deref (.reg 249)) -- _248
    | _ => none
  | 95 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 248))) -- _247
    | _ => none
  | 98 => fun
    | 5 => some (.unary .shared (.reg 211)) -- _258
    | 6 => some (.unary .shared (.unary .deref (.reg 258))) -- _257
    | 7 => some (.unary .deref (.reg 257)) -- _256
    | _ => none
  | 101 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 256))) -- _255
    | 8 => some (.field 0 (.unary .deref (.reg 8))) -- _262
    | 12 => some (.reg 6) -- _264
    | _ => none
  | 104 => fun
    | 2 => some (.ret 14) -- _241
    | _ => none
  | 105 => fun
    | 1 => some (.field 0 (.reg 241)) -- _239
    | 4 => some (.field 1 (.reg 241)) -- _240
    | 15 => some (.unary .shared (.field 5 (.unary .deref (.reg 4)))) -- _280
    | 16 => some (.unary .shared (.unary .deref (.reg 280))) -- _279
    | 17 => some (.unary .deref (.reg 279)) -- _278
    | _ => none
  | 107 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 278))) -- _277
    | 5 => some (.unary .shared (.field 3 (.unary .deref (.reg 4)))) -- _284
    | 6 => some (.unary .shared (.unary .deref (.reg 284))) -- _283
    | 7 => some (.unary .deref (.reg 283)) -- _282
    | _ => none
  | 109 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 282))) -- _281
    | 2 => some (.reg 239) -- _285
    | 4 => some (.reg 5) -- _286
    | 6 => some (.reg 3) -- _287
    | 8 => some (.reg 6) -- _288
    | _ => none
  | 112 => fun
    | 1 => some (.ret 12) -- _275
    | _ => none
  | 113 => fun
    | 0 => some (.unary .branch (.reg 275)) -- _274
    | _ => none
  | 115 => fun
    | 1 => some (.unary .payload (.reg 274)) -- _300
    | 3 => some (.reg 300) -- _273
    | _ => none
  | 117 => fun
    | 3 => some (.reg 10) -- _302
    | 6 => some (.reg 240) -- _303
    | 9 => some (.reg 273) -- _304
    | 11 => some (.ret 15) -- _301
    | _ => none
  | 124 => fun
    | 2 => some (.unary .shared (.field 4 (.reg 301))) -- _310
    | _ => none
  | 135 => fun
    | 1 => some (.reg 301) -- _331
    | 2 => some (.unary .ok (.reg 331)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 15
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 1 (.arg 1)
  | 5 => .field 2 (.arg 1)
  | 6 => .field 3 (.arg 1)
  | 8 => .field 5 (.arg 1)
  | 9 => .field 6 (.arg 1)
  | 10 => .field 7 (.arg 1)
  | 11 => .field 0 (.field 6 (.arg 1))
  | 17 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 18 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 19 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 26 => .ret 2
  | 28 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 29 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 30 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 63 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 64 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 65 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 77 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 78 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 79 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 89 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 90 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 91 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 101 => .field 7 (.field 5 (.arg 1))
  | 102 => .field 6 (.field 1 (.arg 1))
  | 132 => .ret 6
  | 136 => .ret 8
  | 138 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 139 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 140 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 149 => .field 0 (.arg 1)
  | 151 => .field 4 (.field 1 (.arg 1))
  | 155 => .field 0 (.field 6 (.arg 1))
  | 167 => .field 1 (.field 6 (.arg 1))
  | 185 => .field 0 (.field 0 (.field 6 (.arg 1)))
  | 200 => .field 4 (.field 1 (.arg 1))
  | 201 => .field 4 (.field 1 (.arg 1))
  | 211 => .ret 13
  | 212 => .field 0 (.arg 1)
  | 213 => .field 0 (.field 6 (.arg 1))
  | 214 => .field 1 (.field 6 (.arg 1))
  | 215 => .field 2 (.field 6 (.arg 1))
  | 220 => .field 4 (.field 1 (.arg 1))
  | 221 => .field 4 (.field 1 (.arg 1))
  | 224 => .field 1 (.field 7 (.arg 1))
  | 225 => .field 1 (.field 7 (.arg 1))
  | 226 => .field 1 (.field 7 (.arg 1))
  | 227 => .field 1 (.field 7 (.arg 1))
  | 239 => .field 0 (.ret 14)
  | 240 => .field 1 (.ret 14)
  | 241 => .ret 14
  | 242 => .field 7 (.arg 1)
  | 243 => .field 7 (.arg 1)
  | 244 => .ret 2
  | 245 => .field 1 (.field 1 (.arg 1))
  | 246 => .ret 8
  | 247 => .ret 6
  | 248 => .ret 6
  | 249 => .ret 6
  | 250 => .ret 6
  | 255 => .ret 13
  | 256 => .ret 13
  | 257 => .ret 13
  | 258 => .ret 13
  | 262 => .field 0 (.field 5 (.arg 1))
  | 264 => .field 3 (.arg 1)
  | 273 => .ret 12
  | 274 => .ret 12
  | 275 => .ret 12
  | 277 => .field 5 (.field 1 (.arg 1))
  | 278 => .field 5 (.field 1 (.arg 1))
  | 279 => .field 5 (.field 1 (.arg 1))
  | 280 => .field 5 (.field 1 (.arg 1))
  | 281 => .field 3 (.field 1 (.arg 1))
  | 282 => .field 3 (.field 1 (.arg 1))
  | 283 => .field 3 (.field 1 (.arg 1))
  | 284 => .field 3 (.field 1 (.arg 1))
  | 285 => .field 0 (.ret 14)
  | 286 => .field 2 (.arg 1)
  | 287 => .field 0 (.arg 1)
  | 288 => .field 3 (.arg 1)
  | 300 => .ret 12
  | 301 => .ret 15
  | 302 => .field 7 (.arg 1)
  | 303 => .field 1 (.ret 14)
  | 304 => .ret 12
  | 310 => .field 4 (.ret 15)
  | 331 => .ret 15
  | 340 => .field 1 (.field 6 (.arg 1))
  | 342 => .field 0 (.field 0 (.field 6 (.arg 1)))
  | 343 => .field 1 (.field 6 (.arg 1))
  | 344 => .field 2 (.field 6 (.arg 1))
  | 361 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 362 => .bytes [87,72,73,82,32,114,111,117,110,100,32,114,111,111,116,32,118,49]
  | 363 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 364 => .bytes [87,72,73,82,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 365 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 366 => .bytes [87,72,73,82,32,111,111,100,32,101,118,97,108,32,118,49]
  | 367 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 368 => .bytes [66,69,69,80,32,101,120,116,114,97,32,111,111,100,32,112,111,105,110,116,32,118,49]
  | 369 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 370 => .bytes [87,72,73,82,32,66,69,69,80,32,111,111,100,32,101,118,97,108,115,32,118,50]
  | 371 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | 372 => .bytes [87,72,73,82,32,115,104,105,102,116,32,103,97,109,109,97,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper110

namespace helper111
def writes : Nat → Nat → Option Term
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper111


end FormalProof4FHE.HasteBoots.HayateRustSource
