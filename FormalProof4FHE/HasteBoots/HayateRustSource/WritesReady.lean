module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsReady
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callReadyDirect
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _4
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 0
  | 5 => .arg 1
  | 6 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callReadyDirect

namespace callReadyBatch
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _4
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 0
  | 5 => .arg 1
  | 6 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callReadyBatch

namespace callReadyPrefix
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _4
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 0
  | 5 => .arg 1
  | 6 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callReadyPrefix

namespace callReadyWired
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _4
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _5
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 0
  | 5 => .arg 1
  | 6 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callReadyWired

namespace serveDirect
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.field 0 (.unary .deref (.reg 1))) -- _9
    | 4 => some (.unary .shared (.unary .deref (.reg 9))) -- _4
    | 7 => some (.unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))) -- _6
    | 8 => some (.unary .shared (.unary .deref (.reg 6))) -- _5
    | 10 => some (.unary .shared (.unary .deref (.reg 2))) -- _7
    | 12 => some (.unary .shared (.unary .deref (.reg 3))) -- _8
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .field 0 (.arg 0)
  | 5 => .field 0 (.field 1 (.arg 0))
  | 6 => .field 0 (.field 1 (.arg 0))
  | 7 => .arg 1
  | 8 => .arg 2
  | 9 => .field 0 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end serveDirect

namespace serveBatch
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.unary .length (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 0 => some (.ret 1) -- _4
    | _ => none
  | 5 => fun
    | 1 => some (.field 0 (.unary .deref (.reg 1))) -- _15
    | 2 => some (.unary .shared (.unary .deref (.reg 15))) -- _10
    | 5 => some (.unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))) -- _12
    | 6 => some (.unary .shared (.unary .deref (.reg 12))) -- _11
    | 8 => some (.unary .shared (.unary .deref (.reg 2))) -- _13
    | 10 => some (.unary .shared (.unary .deref (.reg 3))) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .ret 1
  | 5 => .length (.arg 1)
  | 6 => .arg 1
  | 10 => .field 0 (.arg 0)
  | 11 => .field 0 (.field 1 (.arg 0))
  | 12 => .field 0 (.field 1 (.arg 0))
  | 13 => .arg 1
  | 14 => .arg 2
  | 15 => .field 0 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end serveBatch

namespace servePrefix
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.unary .length (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 0 => some (.ret 1) -- _4
    | _ => none
  | 5 => fun
    | 1 => some (.field 0 (.unary .deref (.reg 1))) -- _15
    | 2 => some (.unary .shared (.unary .deref (.reg 15))) -- _10
    | 5 => some (.unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))) -- _12
    | 6 => some (.unary .shared (.unary .deref (.reg 12))) -- _11
    | 8 => some (.unary .shared (.unary .deref (.reg 2))) -- _13
    | 10 => some (.unary .shared (.unary .deref (.reg 3))) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .ret 1
  | 5 => .length (.arg 1)
  | 6 => .arg 1
  | 10 => .field 0 (.arg 0)
  | 11 => .field 0 (.field 1 (.arg 0))
  | 12 => .field 0 (.field 1 (.arg 0))
  | 13 => .arg 1
  | 14 => .arg 2
  | 15 => .field 0 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end servePrefix

namespace serveWired
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 5 => some (.unary .shared (.field 1 (.unary .deref (.reg 2)))) -- _6
    | 6 => some (.unary .length (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 0 => some (.ret 1) -- _4
    | _ => none
  | 5 => fun
    | 1 => some (.field 0 (.unary .deref (.reg 1))) -- _15
    | 2 => some (.unary .shared (.unary .deref (.reg 15))) -- _10
    | 5 => some (.unary .shared (.field 0 (.field 1 (.unary .deref (.reg 1))))) -- _12
    | 6 => some (.unary .shared (.unary .deref (.reg 12))) -- _11
    | 8 => some (.unary .shared (.unary .deref (.reg 2))) -- _13
    | 10 => some (.unary .shared (.unary .deref (.reg 3))) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .ret 1
  | 5 => .length (.field 1 (.arg 1))
  | 6 => .field 1 (.arg 1)
  | 10 => .field 0 (.arg 0)
  | 11 => .field 0 (.field 1 (.arg 0))
  | 12 => .field 0 (.field 1 (.arg 0))
  | 13 => .arg 1
  | 14 => .arg 2
  | 15 => .field 0 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end serveWired


end FormalProof4FHE.HasteBoots.HayateRustSource
