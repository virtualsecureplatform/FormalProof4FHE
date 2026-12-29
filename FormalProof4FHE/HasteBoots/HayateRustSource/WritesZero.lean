module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsZero
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace zero
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .arg 1
  | 6 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end zero

namespace packedRounds
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 18 => some (.unary .shared (.unary .deref (.reg 2))) -- _9
    | 19 => some (.ret 1) -- _8
    | _ => none
  | 2 => fun
    | 0 => some (.unary .branch (.reg 8)) -- _7
    | _ => none
  | 7 => fun
    | 1 => some (.unary .payload (.reg 7)) -- _13
    | 2 => some (.reg 13) -- _6
    | _ => none
  | 10 => fun
    | 2 => some (.field 0 (.unary .deref (.reg 2))) -- _15
    | 4 => some (.reg 6) -- _16
    | 9 => some (.unary .shared (.field 0 (.unary .deref (.reg 4)))) -- _20
    | 10 => some (.unary .shared (.unary .deref (.reg 20))) -- _19
    | 11 => some (.unary .deref (.reg 19)) -- _18
    | _ => none
  | 13 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 18))) -- _17
    | 1 => some (.ret 2) -- _14
    | _ => none
  | 17 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 2))) -- _27
    | 7 => some (.unary .shared (.unary .deref (.reg 3))) -- _28
    | _ => none
  | 24 => fun
    | 3 => some (.field 1 (.unary .deref (.reg 2))) -- _34
    | _ => none
  | 27 => fun
    | 5 => some (.unary .shared (.field 0 (.unary .deref (.reg 4)))) -- _40
    | 6 => some (.unary .shared (.unary .deref (.reg 40))) -- _39
    | 7 => some (.unary .deref (.reg 39)) -- _38
    | _ => none
  | 30 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 38))) -- _37
    | 3 => some (.reg 5) -- _41
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3, 4, 5],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .ret 1
  | 7 => .ret 1
  | 8 => .ret 1
  | 9 => .arg 1
  | 13 => .ret 1
  | 14 => .ret 2
  | 15 => .field 0 (.arg 1)
  | 16 => .ret 1
  | 17 => .field 0 (.arg 3)
  | 18 => .field 0 (.arg 3)
  | 19 => .field 0 (.arg 3)
  | 20 => .field 0 (.arg 3)
  | 27 => .arg 1
  | 28 => .arg 2
  | 34 => .field 1 (.arg 1)
  | 37 => .field 0 (.arg 3)
  | 38 => .field 0 (.arg 3)
  | 39 => .field 0 (.arg 3)
  | 40 => .field 0 (.arg 3)
  | 41 => .arg 4
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end packedRounds

namespace packedVisits
def writes : Nat → Nat → Option Term
  | 15 => fun
    | 4 => some (.reg 2) -- _20
    | _ => none
  | 23 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,114,111,117,110,100]) -- _93
    | 9 => some (.unary .shared (.reg 93)) -- _94
    | 10 => some (.reg 94) -- _36
    | 11 => some (.unary .shared (.unary .deref (.reg 36))) -- _35
    | 12 => some (.unary .slice (.reg 35)) -- _34
    | _ => none
  | 26 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]) -- _95
    | 9 => some (.unary .shared (.reg 95)) -- _96
    | 10 => some (.reg 96) -- _42
    | 11 => some (.unary .shared (.unary .deref (.reg 42))) -- _41
    | 12 => some (.unary .slice (.reg 41)) -- _40
    | 14 => some (.reg 2) -- _43
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 20 => .arg 1
  | 34 => .bytes [112,97,99,107,101,100,32,114,111,117,110,100]
  | 35 => .bytes [112,97,99,107,101,100,32,114,111,117,110,100]
  | 36 => .bytes [112,97,99,107,101,100,32,114,111,117,110,100]
  | 40 => .bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]
  | 41 => .bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]
  | 42 => .bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]
  | 43 => .arg 1
  | 93 => .bytes [112,97,99,107,101,100,32,114,111,117,110,100]
  | 94 => .bytes [112,97,99,107,101,100,32,114,111,117,110,100]
  | 95 => .bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]
  | 96 => .bytes [112,97,99,107,101,100,32,105,110,100,101,112,101,110,100,101,110,116,32,99,104,97,108,108,101,110,103,101,115]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end packedVisits

namespace round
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

end round

namespace zeroRounds
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 32 => some (.unary .shared (.unary .deref (.reg 2))) -- _9
    | 33 => some (.ret 1) -- _7
    | _ => none
  | 2 => fun
    | 0 => some (.unary .branch (.reg 7)) -- _6
    | _ => none
  | 6 => fun
    | 1 => some (.unary .payload (.reg 6)) -- _13
    | 2 => some (.reg 13) -- _5
    | _ => none
  | 9 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 2))) -- _16
    | 5 => some (.reg 5) -- _17
    | 10 => some (.unary .shared (.field 0 (.unary .deref (.reg 3)))) -- _21
    | 11 => some (.unary .shared (.unary .deref (.reg 21))) -- _20
    | 12 => some (.unary .deref (.reg 20)) -- _19
    | _ => none
  | 12 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 19))) -- _18
    | _ => none
  | 19 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _28
    | 6 => some (.ret 3) -- _26
    | _ => none
  | 22 => fun
    | 6 => some (.unary .shared (.unary .deref (.reg 2))) -- _36
    | 11 => some (.unary .shared (.field 0 (.unary .deref (.reg 3)))) -- _40
    | 12 => some (.unary .shared (.unary .deref (.reg 40))) -- _39
    | 13 => some (.unary .deref (.reg 39)) -- _38
    | _ => none
  | 25 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 38))) -- _37
    | 1 => some (.ret 4) -- _34
    | _ => none
  | 27 => fun
    | 0 => some (.unary .branch (.reg 34)) -- _33
    | _ => none
  | 29 => fun
    | 1 => some (.unary .payload (.reg 33)) -- _44
    | 2 => some (.reg 44) -- _32
    | 7 => some (.field 1 (.reg 32)) -- _30
    | 9 => some (.field 2 (.reg 32)) -- _31
    | _ => none
  | 51 => fun
    | 6 => some (.unary .shared (.reg 31)) -- _67
    | 7 => some (.unary .shared (.unary .deref (.reg 67))) -- _66
    | 8 => some (.unary .deref (.reg 66)) -- _65
    | _ => none
  | 54 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 65))) -- _64
    | 3 => some (.unary .shared (.field 1 (.unary .deref (.reg 3)))) -- _69
    | 4 => some (.unary .shared (.unary .deref (.reg 69))) -- _68
    | 9 => some (.ret 5) -- _58
    | _ => none
  | 57 => fun
    | 0 => some (.unary .branch (.reg 58)) -- _57
    | _ => none
  | 61 => fun
    | 1 => some (.unary .payload (.reg 57)) -- _75
    | 3 => some (.reg 75) -- _56
    | _ => none
  | 67 => fun
    | 2 => some (.field 1 (.unary .deref (.reg 2))) -- _77
    | 7 => some (.unary .shared (.reg 26)) -- _81
    | 8 => some (.unary .shared (.unary .deref (.reg 81))) -- _80
    | 9 => some (.unary .deref (.reg 80)) -- _79
    | _ => none
  | 70 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 79))) -- _78
    | 5 => some (.unary .shared (.reg 30)) -- _85
    | 6 => some (.unary .shared (.unary .deref (.reg 85))) -- _84
    | 7 => some (.unary .deref (.reg 84)) -- _83
    | _ => none
  | 74 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 83))) -- _82
    | 5 => some (.unary .shared (.field 0 (.reg 56))) -- _89
    | 6 => some (.unary .shared (.unary .deref (.reg 89))) -- _88
    | 7 => some (.unary .deref (.reg 88)) -- _87
    | _ => none
  | 77 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 87))) -- _86
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .ret 1
  | 6 => .ret 1
  | 7 => .ret 1
  | 9 => .arg 1
  | 13 => .ret 1
  | 16 => .arg 1
  | 17 => .ret 1
  | 18 => .field 0 (.arg 2)
  | 19 => .field 0 (.arg 2)
  | 20 => .field 0 (.arg 2)
  | 21 => .field 0 (.arg 2)
  | 26 => .ret 3
  | 28 => .arg 1
  | 30 => .field 1 (.ret 4)
  | 31 => .field 2 (.ret 4)
  | 32 => .ret 4
  | 33 => .ret 4
  | 34 => .ret 4
  | 36 => .arg 1
  | 37 => .field 0 (.arg 2)
  | 38 => .field 0 (.arg 2)
  | 39 => .field 0 (.arg 2)
  | 40 => .field 0 (.arg 2)
  | 44 => .ret 4
  | 56 => .ret 5
  | 57 => .ret 5
  | 58 => .ret 5
  | 64 => .field 2 (.ret 4)
  | 65 => .field 2 (.ret 4)
  | 66 => .field 2 (.ret 4)
  | 67 => .field 2 (.ret 4)
  | 68 => .field 1 (.arg 2)
  | 69 => .field 1 (.arg 2)
  | 75 => .ret 5
  | 77 => .field 1 (.arg 1)
  | 78 => .ret 3
  | 79 => .ret 3
  | 80 => .ret 3
  | 81 => .ret 3
  | 82 => .field 1 (.ret 4)
  | 83 => .field 1 (.ret 4)
  | 84 => .field 1 (.ret 4)
  | 85 => .field 1 (.ret 4)
  | 86 => .field 0 (.ret 5)
  | 87 => .field 0 (.ret 5)
  | 88 => .field 0 (.ret 5)
  | 89 => .field 0 (.ret 5)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end zeroRounds

namespace checks
def writes : Nat → Nat → Option Term
  | 10 => fun
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _19
    | _ => none
  | 31 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 3))) -- _45
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[3],writes,arguments,observations⟩
def proposed : File
  | 3 => .arg 2
  | 19 => .arg 2
  | 45 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end checks


end FormalProof4FHE.HasteBoots.HayateRustSource
