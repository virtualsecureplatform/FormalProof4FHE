module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist3
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace knownStep
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 6 => some (.field 1 (.reg 2)) -- _4
    | 12 => some (.unary .shared (.unary .deref (.reg 4))) -- _7
    | _ => none
  | 2 => fun
    | 2 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 2 => .arg 1
  | 4 => .field 1 (.arg 1)
  | 7 => .field 1 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end knownStep

namespace extractStep
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 22 => some (.field 0 (.reg 2)) -- _3
    | 23 => some (.field 1 (.reg 2)) -- _4
    | 24 => some (.field 2 (.reg 2)) -- _5
    | 27 => some (.unary .shared (.field 0 (.unary .deref (.reg 4)))) -- _6
    | 29 => some (.unary .shared (.field 1 (.unary .deref (.reg 4)))) -- _7
    | 31 => some (.unary .shared (.field 2 (.unary .deref (.reg 4)))) -- _8
    | 40 => some (.unary .shared (.unary .deref (.reg 6))) -- _14
    | 45 => some (.unary .shared (.unary .deref (.reg 5))) -- _18
    | 47 => some (.reg 3) -- _19
    | 48 => some (.binary .index (.reg 18) (.reg 19)) -- _17
    | _ => none
  | 2 => fun
    | 0 => some (.unary .shared (.field 0 (.unary .deref (.reg 17)))) -- _16
    | 1 => some (.unary .shared (.unary .deref (.reg 16))) -- _15
    | 2 => some (.ret 1) -- _12
    | _ => none
  | 4 => fun
    | 0 => some (.unary .mapErr (.reg 12)) -- _11
    | _ => none
  | 6 => fun
    | 0 => some (.unary .branch (.reg 11)) -- _10
    | _ => none
  | 8 => fun
    | 1 => some (.unary .payload (.reg 10)) -- _23
    | 3 => some (.reg 23) -- _9
    | _ => none
  | 11 => fun
    | 4 => some (.unary .deref (.reg 7)) -- _78
    | 5 => some (.unary .shared (.unary .deref (.reg 78))) -- _27
    | 7 => some (.field 1 (.unary .deref (.reg 6))) -- _28
    | 9 => some (.field 0 (.unary .deref (.reg 6))) -- _29
    | 16 => some (.unary .deref (.reg 8)) -- _79
    | 17 => some (.unary .shared (.field 0 (.unary .deref (.reg 79)))) -- _35
    | 19 => some (.reg 3) -- _36
    | 20 => some (.binary .index (.reg 35) (.reg 36)) -- _34
    | _ => none
  | 15 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 34))) -- _33
    | 1 => some (.unary .shared (.unary .deref (.reg 33))) -- _32
    | 2 => some (.unary .deref (.reg 32)) -- _31
    | _ => none
  | 19 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 31))) -- _30
    | 7 => some (.unary .deref (.reg 8)) -- _80
    | 8 => some (.unary .shared (.field 1 (.unary .deref (.reg 80)))) -- _42
    | 10 => some (.reg 3) -- _43
    | 11 => some (.binary .index (.reg 42) (.reg 43)) -- _41
    | _ => none
  | 24 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 41))) -- _40
    | 1 => some (.unary .shared (.unary .deref (.reg 40))) -- _39
    | 2 => some (.unary .deref (.reg 39)) -- _38
    | _ => none
  | 26 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 38))) -- _37
    | 4 => some (.unary .deref (.reg 8)) -- _81
    | 5 => some (.unary .shared (.field 2 (.unary .deref (.reg 81)))) -- _46
    | 7 => some (.reg 3) -- _47
    | 8 => some (.binary .index (.reg 46) (.reg 47)) -- _45
    | _ => none
  | 27 => fun
    | 0 => some (.unary .deref (.reg 45)) -- _44
    | 5 => some (.unary .shared (.field 0 (.reg 9))) -- _51
    | 6 => some (.unary .shared (.unary .deref (.reg 51))) -- _50
    | 7 => some (.unary .deref (.reg 50)) -- _49
    | _ => none
  | 28 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 49))) -- _48
    | 7 => some (.unary .shared (.unary .deref (.reg 5))) -- _57
    | 9 => some (.reg 3) -- _58
    | 10 => some (.binary .index (.reg 57) (.reg 58)) -- _56
    | _ => none
  | 29 => fun
    | 0 => some (.unary .shared (.field 1 (.unary .deref (.reg 56)))) -- _55
    | 1 => some (.unary .shared (.unary .deref (.reg 55))) -- _54
    | 2 => some (.unary .deref (.reg 54)) -- _53
    | _ => none
  | 30 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 53))) -- _52
    | 1 => some (.ret 3) -- _26
    | _ => none
  | 31 => fun
    | 0 => some (.unary .branch (.reg 26)) -- _25
    | _ => none
  | 33 => fun
    | 1 => some (.unary .payload (.reg 25)) -- _62
    | 2 => some (.reg 62) -- _24
    | _ => none
  | 35 => fun
    | 4 => some (.unary .shared (.reg 9)) -- _66
    | 6 => some (.unary .shared (.unary .deref (.reg 6))) -- _67
    | 11 => some (.unary .shared (.reg 24)) -- _71
    | 12 => some (.unary .shared (.unary .deref (.reg 71))) -- _70
    | 13 => some (.unary .deref (.reg 70)) -- _69
    | _ => none
  | 39 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 69))) -- _68
    | _ => none
  | 48 => fun
    | 2 => some (.field 0 (.reg 9)) -- _76
    | 3 => some (.unary .ok (.reg 76)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .field 0 (.ret 1)
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 1 (.arg 1)
  | 5 => .field 2 (.arg 1)
  | 6 => .field 0 (.field 1 (.arg 1))
  | 7 => .field 1 (.field 1 (.arg 1))
  | 8 => .field 2 (.field 1 (.arg 1))
  | 9 => .ret 1
  | 10 => .ret 1
  | 11 => .ret 1
  | 12 => .ret 1
  | 14 => .field 0 (.field 1 (.arg 1))
  | 15 => .field 0 (.idx (.field 2 (.arg 1)) (.field 0 (.arg 1)))
  | 16 => .field 0 (.idx (.field 2 (.arg 1)) (.field 0 (.arg 1)))
  | 17 => .idx (.field 2 (.arg 1)) (.field 0 (.arg 1))
  | 18 => .field 2 (.arg 1)
  | 19 => .field 0 (.arg 1)
  | 23 => .ret 1
  | 24 => .ret 3
  | 25 => .ret 3
  | 26 => .ret 3
  | 27 => .field 1 (.field 1 (.arg 1))
  | 28 => .field 1 (.field 0 (.field 1 (.arg 1)))
  | 29 => .field 0 (.field 0 (.field 1 (.arg 1)))
  | 30 => .idx (.field 0 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 31 => .idx (.field 0 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 32 => .idx (.field 0 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 33 => .idx (.field 0 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 34 => .idx (.field 0 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 35 => .field 0 (.field 2 (.field 1 (.arg 1)))
  | 36 => .field 0 (.arg 1)
  | 37 => .idx (.field 1 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 38 => .idx (.field 1 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 39 => .idx (.field 1 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 40 => .idx (.field 1 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 41 => .idx (.field 1 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 42 => .field 1 (.field 2 (.field 1 (.arg 1)))
  | 43 => .field 0 (.arg 1)
  | 44 => .idx (.field 2 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 45 => .idx (.field 2 (.field 2 (.field 1 (.arg 1)))) (.field 0 (.arg 1))
  | 46 => .field 2 (.field 2 (.field 1 (.arg 1)))
  | 47 => .field 0 (.arg 1)
  | 48 => .field 0 (.ret 1)
  | 49 => .field 0 (.ret 1)
  | 50 => .field 0 (.ret 1)
  | 51 => .field 0 (.ret 1)
  | 52 => .field 1 (.idx (.field 2 (.arg 1)) (.field 0 (.arg 1)))
  | 53 => .field 1 (.idx (.field 2 (.arg 1)) (.field 0 (.arg 1)))
  | 54 => .field 1 (.idx (.field 2 (.arg 1)) (.field 0 (.arg 1)))
  | 55 => .field 1 (.idx (.field 2 (.arg 1)) (.field 0 (.arg 1)))
  | 56 => .idx (.field 2 (.arg 1)) (.field 0 (.arg 1))
  | 57 => .field 2 (.arg 1)
  | 58 => .field 0 (.arg 1)
  | 62 => .ret 3
  | 66 => .ret 1
  | 67 => .field 0 (.field 1 (.arg 1))
  | 68 => .ret 3
  | 69 => .ret 3
  | 70 => .ret 3
  | 71 => .ret 3
  | 76 => .field 0 (.ret 1)
  | 78 => .field 1 (.field 1 (.arg 1))
  | 79 => .field 2 (.field 1 (.arg 1))
  | 80 => .field 2 (.field 1 (.arg 1))
  | 81 => .field 2 (.field 1 (.arg 1))
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end extractStep

namespace directIssue
def writes : Nat → Nat → Option Term
  | 13 => fun
    | 10 => some (.unary .shared (.unary .deref (.reg 2))) -- _30
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 30 => .arg 1
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end directIssue

namespace lookupChild
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 8 => some (.bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]) -- _41
    | 10 => some (.unary .shared (.reg 41)) -- _42
    | 11 => some (.reg 42) -- _7
    | 12 => some (.unary .shared (.unary .deref (.reg 7))) -- _6
    | 13 => some (.unary .slice (.reg 6)) -- _5
    | 16 => some (.unary .shared (.reg 2)) -- _9
    | 17 => some (.unary .shared (.unary .deref (.reg 9))) -- _8
    | _ => none
  | 2 => fun
    | 4 => some (.ret 2) -- _10
    | _ => none
  | 5 => fun
    | 7 => some (.bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]) -- _43
    | 9 => some (.unary .shared (.reg 43)) -- _44
    | 10 => some (.reg 44) -- _16
    | 11 => some (.unary .shared (.unary .deref (.reg 16))) -- _15
    | 12 => some (.unary .slice (.reg 15)) -- _14
    | 17 => some (.bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]) -- _45
    | 19 => some (.unary .shared (.reg 45)) -- _46
    | 20 => some (.reg 46) -- _19
    | 21 => some (.unary .shared (.unary .deref (.reg 19))) -- _18
    | 22 => some (.unary .slice (.reg 18)) -- _17
    | _ => none
  | 6 => fun
    | 9 => some (.bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]) -- _47
    | 11 => some (.unary .shared (.reg 47)) -- _48
    | 12 => some (.reg 48) -- _27
    | 13 => some (.unary .shared (.unary .deref (.reg 27))) -- _26
    | 14 => some (.unary .slice (.reg 26)) -- _25
    | _ => none
  | 14 => fun
    | 7 => some (.bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]) -- _49
    | 9 => some (.unary .shared (.reg 49)) -- _50
    | 10 => some (.reg 50) -- _36
    | 11 => some (.unary .shared (.unary .deref (.reg 36))) -- _35
    | 12 => some (.unary .slice (.reg 35)) -- _34
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 5 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]
  | 6 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]
  | 7 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]
  | 8 => .arg 1
  | 9 => .arg 1
  | 10 => .ret 2
  | 14 => .bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]
  | 15 => .bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]
  | 16 => .bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]
  | 17 => .bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]
  | 18 => .bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]
  | 19 => .bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]
  | 25 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 26 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 27 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 34 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]
  | 35 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]
  | 36 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]
  | 41 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]
  | 42 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,109,117,108,116,105,112,108,105,99,105,116,105,101,115]
  | 43 => .bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]
  | 44 => .bytes [99,108,97,115,115,105,99,97,108,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,118,49]
  | 45 => .bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]
  | 46 => .bytes [112,97,99,107,101,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112]
  | 47 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 48 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,99,104,105,108,100,32,115,101,101,100,32,118,49]
  | 49 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]
  | 50 => .bytes [101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,32,112,97,114,101,110,116,32,115,101,101,100]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end lookupChild

namespace repeatProducts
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

end repeatProducts

namespace productLayer
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 13 => some (.reg 2) -- _8
    | 14 => some (.binary .add (.reg 8) (.size 1)) -- _7
    | _ => none
  | 16 => fun
    | 7 => some (.bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]) -- _124
    | 9 => some (.unary .shared (.reg 124)) -- _125
    | 10 => some (.reg 125) -- _27
    | 11 => some (.unary .shared (.unary .deref (.reg 27))) -- _26
    | 12 => some (.unary .slice (.reg 26)) -- _25
    | _ => none
  | 20 => fun
    | 4 => some (.unary .discriminant (.reg 6)) -- _33
    | _ => none
  | 24 => fun
    | 6 => some (.reg 7) -- _50
    | 11 => some (.unary .shared (.field 0 (.unary .deref (.reg 3)))) -- _54
    | 12 => some (.unary .shared (.unary .deref (.reg 54))) -- _53
    | 13 => some (.unary .deref (.reg 53)) -- _52
    | _ => none
  | 28 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 52))) -- _51
    | _ => none
  | 48 => fun
    | 0 => some (.unary .discriminant (.reg 6)) -- _76
    | _ => none
  | 56 => fun
    | 7 => some (.bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]) -- _126
    | 9 => some (.unary .shared (.reg 126)) -- _127
    | 10 => some (.reg 127) -- _95
    | 11 => some (.unary .shared (.unary .deref (.reg 95))) -- _94
    | 12 => some (.unary .slice (.reg 94)) -- _93
    | _ => none
  | 58 => fun
    | 7 => some (.bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]) -- _128
    | 9 => some (.unary .shared (.reg 128)) -- _129
    | 10 => some (.reg 129) -- _106
    | 11 => some (.unary .shared (.unary .deref (.reg 106))) -- _105
    | 12 => some (.unary .slice (.reg 105)) -- _104
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3, 6],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 6 => .arg 5
  | 7 => .add (.arg 1) (.size 1)
  | 8 => .arg 1
  | 25 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]
  | 26 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]
  | 27 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]
  | 33 => .arg 5
  | 50 => .add (.arg 1) (.size 1)
  | 51 => .field 0 (.arg 2)
  | 52 => .field 0 (.arg 2)
  | 53 => .field 0 (.arg 2)
  | 54 => .field 0 (.arg 2)
  | 76 => .arg 5
  | 93 => .bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]
  | 94 => .bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]
  | 95 => .bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]
  | 104 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | 105 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | 106 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | 124 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]
  | 125 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,98,97,116,99,104,32,97,108,112,104,97]
  | 126 => .bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]
  | 127 => .bytes [77,117,108,116,45,71,75,82,32,99,104,105,108,100,32,101,118,97,108,115,32,118,49]
  | 128 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | 129 => .bytes [77,117,108,116,45,71,75,82,32,108,97,121,101,114,32,102,111,108,100,32,109,117]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end productLayer

namespace helper54
def writes : Nat → Nat → Option Term
  | 4 => fun
    | 1 => some (.reg 3) -- _43
    | _ => none
  | 7 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]) -- _72
    | 9 => some (.unary .shared (.reg 72)) -- _73
    | 10 => some (.reg 73) -- _48
    | 11 => some (.unary .shared (.unary .deref (.reg 48))) -- _47
    | 12 => some (.unary .slice (.reg 47)) -- _46
    | 15 => some (.reg 2) -- _50
    | 17 => some (.reg 2) -- _51
    | 18 => some (.binary .mul (.reg 50) (.reg 51)) -- _49
    | _ => none
  | 8 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]) -- _74
    | 9 => some (.unary .shared (.reg 74)) -- _75
    | 10 => some (.reg 75) -- _62
    | 11 => some (.unary .shared (.unary .deref (.reg 62))) -- _61
    | 12 => some (.unary .slice (.reg 61)) -- _60
    | 15 => some (.reg 2) -- _64
    | 17 => some (.reg 2) -- _65
    | 18 => some (.binary .mul (.reg 64) (.reg 65)) -- _63
    | _ => none
  | 12 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]) -- _76
    | 9 => some (.unary .shared (.reg 76)) -- _77
    | 10 => some (.reg 77) -- _56
    | 11 => some (.unary .shared (.unary .deref (.reg 56))) -- _55
    | 12 => some (.unary .slice (.reg 55)) -- _54
    | 14 => some (.reg 2) -- _57
    | _ => none
  | 14 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]) -- _78
    | 9 => some (.unary .shared (.reg 78)) -- _79
    | 10 => some (.reg 79) -- _70
    | 11 => some (.unary .shared (.unary .deref (.reg 70))) -- _69
    | 12 => some (.unary .slice (.reg 69)) -- _68
    | 14 => some (.reg 2) -- _71
    | _ => none
  | 22 => fun
    | 2 => some (.reg 3) -- _19
    | _ => none
  | 27 => fun
    | 6 => some (.bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]) -- _80
    | 8 => some (.unary .shared (.reg 80)) -- _81
    | 9 => some (.reg 81) -- _23
    | 10 => some (.unary .shared (.unary .deref (.reg 23))) -- _22
    | 11 => some (.unary .slice (.reg 22)) -- _21
    | _ => none
  | 28 => fun
    | 6 => some (.bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]) -- _82
    | 8 => some (.unary .shared (.reg 82)) -- _83
    | 9 => some (.reg 83) -- _28
    | 10 => some (.unary .shared (.unary .deref (.reg 28))) -- _27
    | 11 => some (.unary .slice (.reg 27)) -- _26
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 19 => .arg 2
  | 21 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 22 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 23 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 26 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 27 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 28 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 43 => .arg 2
  | 46 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 47 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 48 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 49 => .mul (.arg 1) (.arg 1)
  | 50 => .arg 1
  | 51 => .arg 1
  | 54 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 55 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 56 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 57 => .arg 1
  | 60 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 61 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 62 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 63 => .mul (.arg 1) (.arg 1)
  | 64 => .arg 1
  | 65 => .arg 1
  | 68 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 69 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 70 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 71 => .arg 1
  | 72 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 73 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 74 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 75 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,109,105,120,105,110,103,32,109,97,116,114,105,120]
  | 76 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 77 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 78 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 79 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,102,105,114,115,116,32,99,104,97,108,108,101,110,103,101]
  | 80 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 81 => .bytes [112,97,99,107,101,100,32,98,97,116,99,104,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 82 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | 83 => .bytes [112,97,99,107,101,100,32,122,101,114,111,32,97,116,111,109,105,99,32,102,105,114,115,116,32,99,111,105,110,115,32,118,52]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper54

namespace helper55
def writes : Nat → Nat → Option Term
  | 4 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]) -- _25
    | 9 => some (.unary .shared (.reg 25)) -- _26
    | 10 => some (.reg 26) -- _15
    | 11 => some (.unary .shared (.unary .deref (.reg 15))) -- _14
    | 12 => some (.unary .slice (.reg 14)) -- _13
    | 14 => some (.unary .shared (.unary .deref (.reg 2))) -- _16
    | _ => none
  | 8 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]) -- _27
    | 9 => some (.unary .shared (.reg 27)) -- _28
    | 10 => some (.reg 28) -- _21
    | 11 => some (.unary .shared (.unary .deref (.reg 21))) -- _20
    | 12 => some (.unary .slice (.reg 20)) -- _19
    | 15 => some (.unary .shared (.reg 3)) -- _23
    | 16 => some (.unary .shared (.unary .deref (.reg 23))) -- _22
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 13 => .bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]
  | 14 => .bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]
  | 15 => .bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]
  | 16 => .arg 1
  | 19 => .bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]
  | 20 => .bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]
  | 21 => .bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]
  | 22 => .arg 2
  | 23 => .arg 2
  | 25 => .bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]
  | 26 => .bytes [112,97,99,107,101,100,32,115,117,109,99,104,101,99,107,32,118,49]
  | 27 => .bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]
  | 28 => .bytes [112,97,99,107,101,100,32,99,108,97,105,109,101,100,32,115,117,109]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper55

namespace variablePoint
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

end variablePoint

namespace stageWeights
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 31 => some (.field 1 (.unary .deref (.reg 1))) -- _9
    | _ => none
  | 1 => fun
    | 2 => some (.field 2 (.unary .deref (.reg 1))) -- _11
    | _ => none
  | 3 => fun
    | 1 => some (.field 6 (.unary .deref (.reg 1))) -- _12
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 9 => .field 1 (.arg 0)
  | 11 => .field 2 (.arg 0)
  | 12 => .field 6 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end stageWeights

namespace helper58
def writes : Nat → Nat → Option Term
  | 13 => fun
    | 7 => some (.bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]) -- _71
    | 9 => some (.unary .shared (.reg 71)) -- _72
    | 10 => some (.reg 72) -- _40
    | 11 => some (.unary .shared (.unary .deref (.reg 40))) -- _39
    | 12 => some (.unary .slice (.reg 39)) -- _38
    | 18 => some (.unary .shared (.unary .deref (.reg 1))) -- _45
    | _ => none
  | 15 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 1))) -- _51
    | _ => none
  | 16 => fun
    | 16 => some (.unary .shared (.field 1 (.unary .deref (.reg 6)))) -- _65
    | 17 => some (.unary .shared (.unary .deref (.reg 65))) -- _64
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 6],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 6 => .arg 5
  | 38 => .bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]
  | 39 => .bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]
  | 40 => .bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]
  | 45 => .arg 0
  | 51 => .arg 0
  | 64 => .field 1 (.arg 5)
  | 65 => .field 1 (.arg 5)
  | 71 => .bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]
  | 72 => .bytes [87,72,73,82,32,90,75,32,105,110,115,116,97,110,99,101,32,118,51]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper58

namespace helper59
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 1))) -- _8
    | 7 => some (.unary .shared (.unary .deref (.reg 3))) -- _10
    | 9 => some (.unary .shared (.unary .deref (.reg 4))) -- _11
    | 11 => some (.unary .shared (.unary .deref (.reg 5))) -- _12
    | 15 => some (.reg 6) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 3, 4, 5, 6],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 8 => .arg 0
  | 10 => .arg 2
  | 11 => .arg 3
  | 12 => .arg 4
  | 14 => .arg 5
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper59

namespace stackedIssue
def writes : Nat → Nat → Option Term
  | 13 => fun
    | 10 => some (.unary .shared (.unary .deref (.reg 2))) -- _30
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 30 => .arg 1
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end stackedIssue

namespace directBind
def writes : Nat → Nat → Option Term
  | 6 => fun
    | 2 => some (.size 0) -- _14
    | _ => none
  | 10 => fun
    | 0 => some (.field 0 (.binary .idx (.unary .deref (.reg 4)) (.reg 14))) -- _13
    | 3 => some (.unary .shared (.unary .deref (.reg 13))) -- _18
    | 4 => some (.field 1 (.reg 18)) -- _17
    | _ => none
  | 22 => fun
    | 6 => some (.unary .shared (.unary .deref (.reg 13))) -- _32
    | 7 => some (.field 0 (.reg 32)) -- _31
    | _ => none
  | 25 => fun
    | 3 => some (.reg 17) -- _35
    | 4 => some (.unary .logTwo (.reg 35)) -- _34
    | _ => none
  | 27 => fun
    | 0 => some (.unary .widen (.reg 34)) -- _33
    | 1 => some (.binary .checkedAdd (.reg 31) (.reg 33)) -- _30
    | _ => none
  | 29 => fun
    | 2 => some (.unary .orElse (.reg 30)) -- _29
    | _ => none
  | 31 => fun
    | 0 => some (.unary .branch (.reg 29)) -- _28
    | _ => none
  | 34 => fun
    | 1 => some (.unary .payload (.reg 28)) -- _40
    | 2 => some (.reg 40) -- _27
    | _ => none
  | 62 => fun
    | 3 => some (.reg 27) -- _60
    | _ => none
  | 90 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 4))) -- _90
    | 6 => some (.ret 1) -- _89
    | _ => none
  | 92 => fun
    | 0 => some (.unary .mapErr (.reg 89)) -- _88
    | _ => none
  | 93 => fun
    | 0 => some (.unary .branch (.reg 88)) -- _87
    | _ => none
  | 95 => fun
    | 1 => some (.unary .payload (.reg 87)) -- _94
    | 3 => some (.reg 94) -- _86
    | _ => none
  | 97 => fun
    | 7 => some (.bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]) -- _135
    | 9 => some (.unary .shared (.reg 135)) -- _136
    | 10 => some (.reg 136) -- _99
    | 11 => some (.unary .shared (.unary .deref (.reg 99))) -- _98
    | 12 => some (.unary .slice (.reg 98)) -- _97
    | 17 => some (.reg 2) -- _103
    | 23 => some (.unary .shared (.unary .deref (.reg 3))) -- _108
    | 24 => some (.ret 2) -- _107
    | _ => none
  | 101 => fun
    | 0 => some (.unary .mapErr (.reg 107)) -- _106
    | _ => none
  | 104 => fun
    | 0 => some (.unary .branch (.reg 106)) -- _105
    | _ => none
  | 108 => fun
    | 1 => some (.unary .payload (.reg 105)) -- _112
    | 2 => some (.reg 112) -- _104
    | 5 => some (.reg 86) -- _113
    | 6 => some (.binary .prepend (.reg 103) (.binary .prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.binary .pair (.reg 104) (.reg 113)))) -- _102
    | 7 => some (.unary .shared (.reg 102)) -- _101
    | 8 => some (.unary .shared (.unary .deref (.reg 101))) -- _100
    | _ => none
  | 117 => fun
    | 3 => some (.reg 27) -- _115
    | 5 => some (.reg 17) -- _116
    | 6 => some (.binary .pair (.reg 115) (.reg 116)) -- _114
    | 7 => some (.unary .ok (.reg 114)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 0 => .pair (.add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))) (.field 1 (.field 0 (.idx (.arg 3) (.size 0))))
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .field 0 (.idx (.arg 3) (.size 0))
  | 14 => .size 0
  | 17 => .field 1 (.field 0 (.idx (.arg 3) (.size 0)))
  | 18 => .field 0 (.idx (.arg 3) (.size 0))
  | 27 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 28 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 29 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 30 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 31 => .field 0 (.field 0 (.idx (.arg 3) (.size 0)))
  | 32 => .field 0 (.idx (.arg 3) (.size 0))
  | 33 => .logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0))))
  | 34 => .logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0))))
  | 35 => .field 1 (.field 0 (.idx (.arg 3) (.size 0)))
  | 40 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 60 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 86 => .ret 1
  | 87 => .ret 1
  | 88 => .ret 1
  | 89 => .ret 1
  | 90 => .arg 3
  | 94 => .ret 1
  | 97 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | 98 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | 99 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | 100 => .prepend (.arg 1) (.prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.pair (.ret 2) (.ret 1)))
  | 101 => .prepend (.arg 1) (.prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.pair (.ret 2) (.ret 1)))
  | 102 => .prepend (.arg 1) (.prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.pair (.ret 2) (.ret 1)))
  | 103 => .arg 1
  | 104 => .ret 2
  | 105 => .ret 2
  | 106 => .ret 2
  | 107 => .ret 2
  | 108 => .arg 2
  | 112 => .ret 2
  | 113 => .ret 1
  | 114 => .pair (.add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))) (.field 1 (.field 0 (.idx (.arg 3) (.size 0))))
  | 115 => .add (.field 0 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 116 => .field 1 (.field 0 (.idx (.arg 3) (.size 0)))
  | 135 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | 136 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end directBind

namespace tupleDraw
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 8 => some (.bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]) -- _37
    | 10 => some (.unary .shared (.reg 37)) -- _38
    | 11 => some (.reg 38) -- _8
    | 12 => some (.unary .shared (.unary .deref (.reg 8))) -- _7
    | 13 => some (.unary .slice (.reg 7)) -- _6
    | _ => none
  | 9 => fun
    | 7 => some (.bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]) -- _39
    | 9 => some (.unary .shared (.reg 39)) -- _40
    | 10 => some (.reg 40) -- _22
    | 11 => some (.unary .shared (.unary .deref (.reg 22))) -- _21
    | 12 => some (.unary .slice (.reg 21)) -- _20
    | _ => none
  | 16 => fun
    | 7 => some (.bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]) -- _41
    | 9 => some (.unary .shared (.reg 41)) -- _42
    | 10 => some (.reg 42) -- _33
    | 11 => some (.unary .shared (.unary .deref (.reg 33))) -- _32
    | 12 => some (.unary .slice (.reg 32)) -- _31
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 6 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]
  | 7 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]
  | 8 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]
  | 20 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 21 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 22 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 31 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 32 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 33 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 37 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]
  | 38 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,104,97,115,104,32,99,104,97,108,108,101,110,103,101]
  | 39 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 40 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 41 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | 42 => .bytes [101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,114,101,99,105,112,114,111,99,97,108,32,99,104,97,108,108,101,110,103,101]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end tupleDraw

namespace productCubics
def writes : Nat → Nat → Option Term
  | 14 => fun
    | 7 => some (.bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]) -- _49
    | 9 => some (.unary .shared (.reg 49)) -- _50
    | 10 => some (.reg 50) -- _26
    | 11 => some (.unary .shared (.unary .deref (.reg 26))) -- _25
    | 12 => some (.unary .slice (.reg 25)) -- _24
    | _ => none
  | 16 => fun
    | 7 => some (.bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]) -- _51
    | 9 => some (.unary .shared (.reg 51)) -- _52
    | 10 => some (.reg 52) -- _39
    | 11 => some (.unary .shared (.unary .deref (.reg 39))) -- _38
    | 12 => some (.unary .slice (.reg 38)) -- _37
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 24 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 25 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 26 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 37 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]
  | 38 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]
  | 39 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]
  | 49 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 50 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 51 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]
  | 52 => .bytes [77,117,108,116,45,71,75,82,32,115,117,109,99,104,101,99,107,32,114,104,111]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end productCubics


end FormalProof4FHE.HasteBoots.HayateRustSource
