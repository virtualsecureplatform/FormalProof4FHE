module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist7
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace helper112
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

end helper112

namespace helper113
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.field 0 (.reg 2)) -- _3
    | 5 => some (.unary .shared (.reg 3)) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 5))) -- _4
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 0 (.arg 1)
  | 5 => .field 0 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper113

namespace helper114
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.field 0 (.reg 2)) -- _3
    | 5 => some (.unary .shared (.reg 3)) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 5))) -- _4
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 0 (.arg 1)
  | 5 => .field 0 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper114

namespace tableWorker
def writes : Nat → Nat → Option Term
  | 2 => fun
    | 10 => some (.field 1 (.unary .deref (.reg 1))) -- _49
    | 11 => some (.unary .shared (.unary .deref (.reg 49))) -- _16
    | 13 => some (.field 3 (.unary .deref (.reg 1))) -- _50
    | 14 => some (.unary .shared (.unary .deref (.reg 50))) -- _17
    | 16 => some (.field 5 (.unary .deref (.reg 1))) -- _51
    | 17 => some (.unary .shared (.unary .deref (.reg 51))) -- _18
    | 19 => some (.field 6 (.unary .deref (.reg 1))) -- _19
    | 21 => some (.unary .shared (.unary .deref (.reg 2))) -- _20
    | 23 => some (.reg 4) -- _21
    | _ => none
  | 4 => fun
    | 1 => some (.ret 1) -- _15
    | _ => none
  | 6 => fun
    | 0 => some (.unary .branch (.reg 15)) -- _14
    | _ => none
  | 9 => fun
    | 1 => some (.unary .payload (.reg 14)) -- _28
    | 2 => some (.reg 28) -- _13
    | _ => none
  | 12 => fun
    | 4 => some (.reg 3) -- _31
    | 6 => some (.unary .shared (.unary .deref (.reg 2))) -- _32
    | 11 => some (.unary .shared (.reg 13)) -- _36
    | 12 => some (.unary .shared (.unary .deref (.reg 36))) -- _35
    | 13 => some (.unary .deref (.reg 35)) -- _34
    | _ => none
  | 16 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 34))) -- _33
    | _ => none
  | 19 => fun
    | 3 => some (.ret 2) -- _29
    | _ => none
  | 23 => fun
    | 3 => some (.field 6 (.unary .deref (.reg 1))) -- _45
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .ret 1
  | 14 => .ret 1
  | 15 => .ret 1
  | 16 => .field 1 (.arg 0)
  | 17 => .field 3 (.arg 0)
  | 18 => .field 5 (.arg 0)
  | 19 => .field 6 (.arg 0)
  | 20 => .arg 1
  | 21 => .arg 3
  | 28 => .ret 1
  | 29 => .ret 2
  | 31 => .arg 2
  | 32 => .arg 1
  | 33 => .ret 1
  | 34 => .ret 1
  | 35 => .ret 1
  | 36 => .ret 1
  | 45 => .field 6 (.arg 0)
  | 49 => .field 1 (.arg 0)
  | 50 => .field 3 (.arg 0)
  | 51 => .field 5 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end tableWorker

namespace helper116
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

end helper116

namespace helper117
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

end helper117

namespace tableLeaves
def writes : Nat → Nat → Option Term
  | 33 => fun
    | 5 => some (.reg 4) -- _45
    | 7 => some (.unary .shared (.unary .deref (.reg 1))) -- _46
    | _ => none
  | 36 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 7))) -- _52
    | 4 => some (.unary .length (.reg 52)) -- _51
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 4, 7],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 4 => .arg 3
  | 7 => .arg 6
  | 45 => .arg 3
  | 46 => .arg 0
  | 51 => .length (.arg 6)
  | 52 => .arg 6
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end tableLeaves

namespace tableBlock
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.reg 1) -- _6
    | _ => none
  | 1 => fun
    | 1 => some (.unary .shared (.unary .deref (.reg 2))) -- _7
    | 3 => some (.reg 3) -- _8
    | 5 => some (.unary .shared (.unary .deref (.reg 5))) -- _9
    | _ => none
  | 2 => fun
    | 2 => some (.reg 4) -- _11
    | _ => none
  | 5 => fun
    | 1 => some (.unary .shared (.unary .deref (.reg 2))) -- _12
    | 3 => some (.reg 3) -- _13
    | 5 => some (.unary .shared (.unary .deref (.reg 5))) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4, 5],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 0
  | 7 => .arg 1
  | 8 => .arg 2
  | 9 => .arg 4
  | 11 => .arg 3
  | 12 => .arg 1
  | 13 => .arg 2
  | 14 => .arg 4
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end tableBlock


end FormalProof4FHE.HasteBoots.HayateRustSource
