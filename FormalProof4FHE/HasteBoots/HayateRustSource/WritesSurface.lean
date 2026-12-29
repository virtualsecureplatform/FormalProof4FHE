module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsSurface
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callDirect
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _5
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _7
    | 8 => some (.unary .shared (.unary .deref (.reg 4))) -- _8
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 0
  | 6 => .arg 1
  | 7 => .arg 2
  | 8 => .arg 3
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callDirect

namespace callBatch
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _5
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _7
    | 8 => some (.unary .shared (.unary .deref (.reg 4))) -- _8
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 0
  | 6 => .arg 1
  | 7 => .arg 2
  | 8 => .arg 3
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callBatch

namespace callPrefix
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _5
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _7
    | 8 => some (.unary .shared (.unary .deref (.reg 4))) -- _8
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 0
  | 6 => .arg 1
  | 7 => .arg 2
  | 8 => .arg 3
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callPrefix

namespace callWired
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _5
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.unary .shared (.unary .deref (.reg 3))) -- _7
    | 8 => some (.unary .shared (.unary .deref (.reg 4))) -- _8
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 0
  | 6 => .arg 1
  | 7 => .arg 2
  | 8 => .arg 3
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end callWired


end FormalProof4FHE.HasteBoots.HayateRustSource
