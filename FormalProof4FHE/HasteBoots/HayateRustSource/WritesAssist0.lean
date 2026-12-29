module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist0
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace profileHash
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

end profileHash

namespace trustedParent
def writes : Nat → Nat → Option Term
  | 10 => fun
    | 3 => some (.field 0 (.unary .deref (.reg 1))) -- _12
    | _ => none
  | 11 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 1))) -- _16
    | 6 => some (.ret 1) -- _15
    | _ => none
  | 12 => fun
    | 2 => some (.field 0 (.unary .deref (.reg 1))) -- _18
    | _ => none
  | 14 => fun
    | 0 => some (.unary .shared (.field 0 (.reg 15))) -- _14
    | 1 => some (.unary .shared (.unary .deref (.reg 14))) -- _13
    | _ => none
  | 15 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 1))) -- _22
    | 6 => some (.ret 3) -- _21
    | _ => none
  | 16 => fun
    | 2 => some (.field 0 (.unary .deref (.reg 1))) -- _24
    | _ => none
  | 20 => fun
    | 0 => some (.unary .shared (.field 0 (.reg 21))) -- _20
    | 1 => some (.unary .shared (.unary .deref (.reg 20))) -- _19
    | _ => none
  | 21 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 1))) -- _28
    | 6 => some (.ret 5) -- _27
    | _ => none
  | 22 => fun
    | 2 => some (.field 0 (.unary .deref (.reg 1))) -- _30
    | _ => none
  | 23 => fun
    | 9 => some (.bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]) -- _47
    | 11 => some (.unary .shared (.reg 47)) -- _48
    | 12 => some (.reg 48) -- _44
    | 13 => some (.unary .shared (.unary .deref (.reg 44))) -- _43
    | 14 => some (.unary .slice (.reg 43)) -- _42
    | 16 => some (.unary .shared (.unary .deref (.reg 1))) -- _45
    | _ => none
  | 27 => fun
    | 0 => some (.unary .shared (.field 0 (.reg 27))) -- _26
    | 1 => some (.unary .shared (.unary .deref (.reg 26))) -- _25
    | _ => none
  | 28 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 1))) -- _34
    | 6 => some (.ret 8) -- _33
    | _ => none
  | 29 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 1))) -- _38
    | 6 => some (.ret 9) -- _37
    | _ => none
  | 36 => fun
    | 0 => some (.unary .shared (.field 0 (.reg 33))) -- _32
    | 1 => some (.unary .shared (.unary .deref (.reg 32))) -- _31
    | _ => none
  | 38 => fun
    | 0 => some (.unary .shared (.field 0 (.reg 37))) -- _36
    | 1 => some (.unary .shared (.unary .deref (.reg 36))) -- _35
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 12 => .field 0 (.arg 0)
  | 13 => .field 0 (.ret 1)
  | 14 => .field 0 (.ret 1)
  | 15 => .ret 1
  | 16 => .arg 0
  | 18 => .field 0 (.arg 0)
  | 19 => .field 0 (.ret 3)
  | 20 => .field 0 (.ret 3)
  | 21 => .ret 3
  | 22 => .arg 0
  | 24 => .field 0 (.arg 0)
  | 25 => .field 0 (.ret 5)
  | 26 => .field 0 (.ret 5)
  | 27 => .ret 5
  | 28 => .arg 0
  | 30 => .field 0 (.arg 0)
  | 31 => .field 0 (.ret 8)
  | 32 => .field 0 (.ret 8)
  | 33 => .ret 8
  | 34 => .arg 0
  | 35 => .field 0 (.ret 9)
  | 36 => .field 0 (.ret 9)
  | 37 => .ret 9
  | 38 => .arg 0
  | 42 => .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]
  | 43 => .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]
  | 44 => .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]
  | 45 => .arg 0
  | 47 => .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]
  | 48 => .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end trustedParent

namespace helper2
def writes : Nat → Nat → Option Term
  | 136 => fun
    | 21 => some (.unary .shared (.unary .deref (.reg 2))) -- _183
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 183 => .arg 1
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper2

namespace helper3
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 31 => some (.field 0 (.unary .deref (.reg 1))) -- _52
    | 32 => some (.unary .shared (.unary .deref (.reg 52))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 6 => .field 0 (.arg 0)
  | 52 => .field 0 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper3

namespace parentContexts
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 28 => some (.field 0 (.unary .deref (.reg 1))) -- _32
    | 29 => some (.unary .shared (.unary .deref (.reg 32))) -- _7
    | 31 => some (.field 1 (.unary .deref (.reg 1))) -- _33
    | 32 => some (.unary .shared (.unary .deref (.reg 33))) -- _8
    | 34 => some (.field 2 (.unary .deref (.reg 1))) -- _34
    | 35 => some (.unary .shared (.unary .deref (.reg 34))) -- _9
    | 37 => some (.field 3 (.unary .deref (.reg 1))) -- _35
    | 38 => some (.unary .shared (.unary .deref (.reg 35))) -- _10
    | 40 => some (.field 4 (.unary .deref (.reg 1))) -- _36
    | 41 => some (.unary .shared (.unary .deref (.reg 36))) -- _11
    | 43 => some (.field 5 (.unary .deref (.reg 1))) -- _37
    | 44 => some (.unary .shared (.unary .deref (.reg 37))) -- _12
    | 47 => some (.size 0) -- _14
    | _ => none
  | 2 => fun
    | 0 => some (.binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 14)) -- _38
    | 1 => some (.unary .shared (.unary .deref (.reg 38))) -- _13
    | 4 => some (.size 1) -- _17
    | _ => none
  | 4 => fun
    | 0 => some (.binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 17)) -- _39
    | 1 => some (.unary .shared (.unary .deref (.reg 39))) -- _16
    | 4 => some (.size 2) -- _20
    | _ => none
  | 6 => fun
    | 0 => some (.binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 20)) -- _40
    | 1 => some (.unary .shared (.unary .deref (.reg 40))) -- _19
    | 4 => some (.size 3) -- _23
    | _ => none
  | 8 => fun
    | 0 => some (.binary .idx (.field 6 (.unary .deref (.reg 1))) (.reg 23)) -- _41
    | 1 => some (.unary .shared (.unary .deref (.reg 41))) -- _22
    | 3 => some (.field 7 (.unary .deref (.reg 1))) -- _42
    | 4 => some (.unary .shared (.unary .deref (.reg 42))) -- _25
    | 6 => some (.field 0 (.field 8 (.unary .deref (.reg 1)))) -- _43
    | 7 => some (.unary .shared (.unary .deref (.reg 43))) -- _26
    | 9 => some (.field 1 (.field 8 (.unary .deref (.reg 1)))) -- _44
    | 10 => some (.unary .shared (.unary .deref (.reg 44))) -- _27
    | 12 => some (.field 2 (.field 8 (.unary .deref (.reg 1)))) -- _45
    | 13 => some (.unary .shared (.unary .deref (.reg 45))) -- _28
    | 15 => some (.field 3 (.field 8 (.unary .deref (.reg 1)))) -- _46
    | 16 => some (.unary .shared (.unary .deref (.reg 46))) -- _29
    | 18 => some (.field 4 (.field 8 (.unary .deref (.reg 1)))) -- _47
    | 19 => some (.unary .shared (.unary .deref (.reg 47))) -- _30
    | 21 => some (.field 5 (.field 8 (.unary .deref (.reg 1)))) -- _48
    | 22 => some (.unary .shared (.unary .deref (.reg 48))) -- _31
    | 23 => some (.binary .prepend (.reg 7) (.binary .prepend (.reg 8) (.binary .prepend (.reg 9) (.binary .prepend (.reg 10) (.binary .prepend (.reg 11) (.binary .prepend (.reg 12) (.binary .prepend (.reg 13) (.binary .prepend (.reg 16) (.binary .prepend (.reg 19) (.binary .prepend (.reg 22) (.binary .prepend (.reg 25) (.binary .prepend (.reg 26) (.binary .prepend (.reg 27) (.binary .prepend (.reg 28) (.binary .prepend (.reg 29) (.binary .pair (.reg 30) (.reg 31))))))))))))))))) -- _6
    | 24 => some (.unary .shared (.reg 6)) -- _5
    | 25 => some (.unary .shared (.unary .deref (.reg 5))) -- _4
    | 26 => some (.unary .slice (.reg 4)) -- _3
    | 27 => some (.ret 1) -- _2
    | _ => none
  | 10 => fun
    | 0 => some (.unary .mapErr (.reg 2)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .ret 1
  | 3 => .prepend (.field 0 (.arg 0)) (.prepend (.field 1 (.arg 0)) (.prepend (.field 2 (.arg 0)) (.prepend (.field 3 (.arg 0)) (.prepend (.field 4 (.arg 0)) (.prepend (.field 5 (.arg 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 1)) (.prepend (.idx (.field 6 (.arg 0)) (.size 2)) (.prepend (.idx (.field 6 (.arg 0)) (.size 3)) (.prepend (.field 7 (.arg 0)) (.prepend (.field 0 (.field 8 (.arg 0))) (.prepend (.field 1 (.field 8 (.arg 0))) (.prepend (.field 2 (.field 8 (.arg 0))) (.prepend (.field 3 (.field 8 (.arg 0))) (.pair (.field 4 (.field 8 (.arg 0))) (.field 5 (.field 8 (.arg 0))))))))))))))))))
  | 4 => .prepend (.field 0 (.arg 0)) (.prepend (.field 1 (.arg 0)) (.prepend (.field 2 (.arg 0)) (.prepend (.field 3 (.arg 0)) (.prepend (.field 4 (.arg 0)) (.prepend (.field 5 (.arg 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 1)) (.prepend (.idx (.field 6 (.arg 0)) (.size 2)) (.prepend (.idx (.field 6 (.arg 0)) (.size 3)) (.prepend (.field 7 (.arg 0)) (.prepend (.field 0 (.field 8 (.arg 0))) (.prepend (.field 1 (.field 8 (.arg 0))) (.prepend (.field 2 (.field 8 (.arg 0))) (.prepend (.field 3 (.field 8 (.arg 0))) (.pair (.field 4 (.field 8 (.arg 0))) (.field 5 (.field 8 (.arg 0))))))))))))))))))
  | 5 => .prepend (.field 0 (.arg 0)) (.prepend (.field 1 (.arg 0)) (.prepend (.field 2 (.arg 0)) (.prepend (.field 3 (.arg 0)) (.prepend (.field 4 (.arg 0)) (.prepend (.field 5 (.arg 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 1)) (.prepend (.idx (.field 6 (.arg 0)) (.size 2)) (.prepend (.idx (.field 6 (.arg 0)) (.size 3)) (.prepend (.field 7 (.arg 0)) (.prepend (.field 0 (.field 8 (.arg 0))) (.prepend (.field 1 (.field 8 (.arg 0))) (.prepend (.field 2 (.field 8 (.arg 0))) (.prepend (.field 3 (.field 8 (.arg 0))) (.pair (.field 4 (.field 8 (.arg 0))) (.field 5 (.field 8 (.arg 0))))))))))))))))))
  | 6 => .prepend (.field 0 (.arg 0)) (.prepend (.field 1 (.arg 0)) (.prepend (.field 2 (.arg 0)) (.prepend (.field 3 (.arg 0)) (.prepend (.field 4 (.arg 0)) (.prepend (.field 5 (.arg 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 0)) (.prepend (.idx (.field 6 (.arg 0)) (.size 1)) (.prepend (.idx (.field 6 (.arg 0)) (.size 2)) (.prepend (.idx (.field 6 (.arg 0)) (.size 3)) (.prepend (.field 7 (.arg 0)) (.prepend (.field 0 (.field 8 (.arg 0))) (.prepend (.field 1 (.field 8 (.arg 0))) (.prepend (.field 2 (.field 8 (.arg 0))) (.prepend (.field 3 (.field 8 (.arg 0))) (.pair (.field 4 (.field 8 (.arg 0))) (.field 5 (.field 8 (.arg 0))))))))))))))))))
  | 7 => .field 0 (.arg 0)
  | 8 => .field 1 (.arg 0)
  | 9 => .field 2 (.arg 0)
  | 10 => .field 3 (.arg 0)
  | 11 => .field 4 (.arg 0)
  | 12 => .field 5 (.arg 0)
  | 13 => .idx (.field 6 (.arg 0)) (.size 0)
  | 14 => .size 0
  | 16 => .idx (.field 6 (.arg 0)) (.size 1)
  | 17 => .size 1
  | 19 => .idx (.field 6 (.arg 0)) (.size 2)
  | 20 => .size 2
  | 22 => .idx (.field 6 (.arg 0)) (.size 3)
  | 23 => .size 3
  | 25 => .field 7 (.arg 0)
  | 26 => .field 0 (.field 8 (.arg 0))
  | 27 => .field 1 (.field 8 (.arg 0))
  | 28 => .field 2 (.field 8 (.arg 0))
  | 29 => .field 3 (.field 8 (.arg 0))
  | 30 => .field 4 (.field 8 (.arg 0))
  | 31 => .field 5 (.field 8 (.arg 0))
  | 32 => .field 0 (.arg 0)
  | 33 => .field 1 (.arg 0)
  | 34 => .field 2 (.arg 0)
  | 35 => .field 3 (.arg 0)
  | 36 => .field 4 (.arg 0)
  | 37 => .field 5 (.arg 0)
  | 38 => .idx (.field 6 (.arg 0)) (.size 0)
  | 39 => .idx (.field 6 (.arg 0)) (.size 1)
  | 40 => .idx (.field 6 (.arg 0)) (.size 2)
  | 41 => .idx (.field 6 (.arg 0)) (.size 3)
  | 42 => .field 7 (.arg 0)
  | 43 => .field 0 (.field 8 (.arg 0))
  | 44 => .field 1 (.field 8 (.arg 0))
  | 45 => .field 2 (.field 8 (.arg 0))
  | 46 => .field 3 (.field 8 (.arg 0))
  | 47 => .field 4 (.field 8 (.arg 0))
  | 48 => .field 5 (.field 8 (.arg 0))
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end parentContexts

namespace mainOracles
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 15 => some (.unary .shared (.unary .deref (.reg 1))) -- _9
    | _ => none
  | 16 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 1))) -- _20
    | 8 => some (.unary .shared (.field 0 (.unary .deref (.reg 2)))) -- _24
    | 9 => some (.unary .shared (.unary .deref (.reg 24))) -- _23
    | 10 => some (.unary .deref (.reg 23)) -- _22
    | _ => none
  | 21 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 22))) -- _21
    | 2 => some (.ret 2) -- _19
    | _ => none
  | 23 => fun
    | 0 => some (.unary .ok (.reg 19)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 2
  | 1 => .arg 0
  | 2 => .arg 1
  | 9 => .arg 0
  | 19 => .ret 2
  | 20 => .arg 0
  | 21 => .field 0 (.arg 1)
  | 22 => .field 0 (.arg 1)
  | 23 => .field 0 (.arg 1)
  | 24 => .field 0 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end mainOracles

namespace taus
def writes : Nat → Nat → Option Term
  | 12 => fun
    | 2 => some (.reg 4) -- _17
    | _ => none
  | 15 => fun
    | 6 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]) -- _41
    | 8 => some (.unary .shared (.reg 41)) -- _42
    | 9 => some (.reg 42) -- _21
    | 10 => some (.unary .shared (.unary .deref (.reg 21))) -- _20
    | 11 => some (.unary .slice (.reg 20)) -- _19
    | _ => none
  | 16 => fun
    | 6 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]) -- _43
    | 8 => some (.unary .shared (.reg 43)) -- _44
    | 9 => some (.reg 44) -- _26
    | 10 => some (.unary .shared (.unary .deref (.reg 26))) -- _25
    | 11 => some (.unary .slice (.reg 25)) -- _24
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[4],writes,arguments,observations⟩
def proposed : File
  | 4 => .arg 3
  | 17 => .arg 3
  | 19 => .bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 20 => .bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 21 => .bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 24 => .bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 25 => .bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 26 => .bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 41 => .bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 42 => .bytes [72,97,115,116,101,66,111,111,116,115,32,82,111,108,101,45,48,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 43 => .bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | 44 => .bytes [72,97,115,116,101,66,111,111,116,115,32,115,104,97,114,101,100,45,107,101,121,32,102,111,108,100,32,116,97,117,115,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end taus

namespace rotationLoop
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

end rotationLoop

namespace matrixContext
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 1))) -- _3
    | 5 => some (.ret 1) -- _2
    | _ => none
  | 2 => fun
    | 0 => some (.unary .ok (.reg 2)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .ret 1
  | 3 => .arg 0
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end matrixContext

namespace helper9
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 26 => some (.unary .shared (.unary .deref (.reg 1))) -- _5
    | 29 => some (.unary .shared (.field 0 (.unary .deref (.reg 2)))) -- _7
    | 30 => some (.unary .shared (.unary .deref (.reg 7))) -- _6
    | _ => none
  | 8 => fun
    | 4 => some (.field 0 (.unary .deref (.reg 1))) -- _31
    | 5 => some (.unary .shared (.unary .deref (.reg 31))) -- _15
    | 7 => some (.unary .shared (.unary .deref (.reg 2))) -- _16
    | _ => none
  | 20 => fun
    | 6 => some (.field 2 (.unary .deref (.reg 1))) -- _32
    | 7 => some (.unary .shared (.unary .deref (.reg 32))) -- _24
    | 9 => some (.unary .shared (.unary .deref (.reg 2))) -- _25
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 5 => .arg 0
  | 6 => .field 0 (.arg 1)
  | 7 => .field 0 (.arg 1)
  | 15 => .field 0 (.arg 0)
  | 16 => .arg 1
  | 24 => .field 2 (.arg 0)
  | 25 => .arg 1
  | 31 => .field 0 (.arg 0)
  | 32 => .field 2 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper9

namespace paramContexts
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

end paramContexts

namespace virtualBind
def writes : Nat → Nat → Option Term
  | 8 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 5))) -- _14
    | _ => none
  | 128 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 5))) -- _121
    | _ => none
  | 135 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]) -- _191
    | 9 => some (.unary .shared (.reg 191)) -- _192
    | 10 => some (.reg 192) -- _130
    | 11 => some (.unary .shared (.unary .deref (.reg 130))) -- _129
    | 12 => some (.unary .slice (.reg 129)) -- _128
    | _ => none
  | 139 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 3))) -- _142
    | _ => none
  | 149 => fun
    | 8 => some (.unary .shared (.unary .deref (.reg 4))) -- _151
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[3, 4, 5],writes,arguments,observations⟩
def proposed : File
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 14 => .arg 4
  | 121 => .arg 4
  | 128 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]
  | 129 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]
  | 130 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]
  | 142 => .arg 2
  | 151 => .arg 3
  | 191 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]
  | 192 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,114,97,100,105,120,32,100,101,99,111,109,112,111,115,105,116,105,111,110,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end virtualBind

namespace accBind
def writes : Nat → Nat → Option Term
  | 13 => fun
    | 2 => some (.size 0) -- _20
    | _ => none
  | 15 => fun
    | 0 => some (.field 0 (.binary .idx (.unary .deref (.reg 5)) (.reg 20))) -- _19
    | _ => none
  | 70 => fun
    | 8 => some (.size 0) -- _80
    | _ => none
  | 75 => fun
    | 0 => some (.field 0 (.binary .idx (.unary .deref (.reg 5)) (.reg 80))) -- _127
    | 1 => some (.unary .shared (.unary .deref (.reg 127))) -- _79
    | _ => none
  | 83 => fun
    | 9 => some (.size 1) -- _95
    | _ => none
  | 85 => fun
    | 0 => some (.field 0 (.binary .idx (.unary .deref (.reg 5)) (.reg 95))) -- _128
    | 1 => some (.unary .shared (.unary .deref (.reg 128))) -- _94
    | _ => none
  | 98 => fun
    | 8 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]) -- _144
    | 10 => some (.unary .shared (.reg 144)) -- _145
    | 11 => some (.reg 145) -- _108
    | 12 => some (.unary .shared (.unary .deref (.reg 108))) -- _107
    | 13 => some (.unary .slice (.reg 107)) -- _106
    | _ => none
  | 100 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 19))) -- _119
    | 6 => some (.field 0 (.reg 119)) -- _118
    | _ => none
  | 102 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 19))) -- _121
    | 3 => some (.field 1 (.reg 121)) -- _120
    | _ => none
  | 104 => fun
    | 4 => some (.bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]) -- _146
    | 6 => some (.unary .shared (.reg 146)) -- _147
    | 7 => some (.reg 147) -- _124
    | 8 => some (.unary .shared (.unary .deref (.reg 124))) -- _123
    | 9 => some (.unary .slice (.reg 123)) -- _122
    | 10 => some (.ret 4) -- _116
    | _ => none
  | 106 => fun
    | 0 => some (.unary .mapErr (.reg 116)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[5],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 4
  | 5 => .arg 4
  | 19 => .field 0 (.idx (.arg 4) (.size 0))
  | 20 => .size 0
  | 79 => .field 0 (.idx (.arg 4) (.size 0))
  | 80 => .size 0
  | 94 => .field 0 (.idx (.arg 4) (.size 1))
  | 95 => .size 1
  | 106 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]
  | 107 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]
  | 108 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]
  | 116 => .ret 4
  | 118 => .field 0 (.field 0 (.idx (.arg 4) (.size 0)))
  | 119 => .field 0 (.idx (.arg 4) (.size 0))
  | 120 => .field 1 (.field 0 (.idx (.arg 4) (.size 0)))
  | 121 => .field 0 (.idx (.arg 4) (.size 0))
  | 122 => .bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]
  | 123 => .bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]
  | 124 => .bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]
  | 127 => .field 0 (.idx (.arg 4) (.size 0))
  | 128 => .field 0 (.idx (.arg 4) (.size 1))
  | 144 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]
  | 145 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,97,99,99,117,109,117,108,97,116,111,114,32,118,49,54]
  | 146 => .bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]
  | 147 => .bytes [97,99,99,117,109,117,108,97,116,111,114,32,105,110,100,101,112,101,110,100,101,110,116,32,108,97,110,101,32,99,104,97,108,108,101,110,103,101,115]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end accBind

namespace helper13
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 40 => some (.unary .shared (.unary .deref (.reg 5))) -- _9
    | _ => none
  | 67 => fun
    | 8 => some (.field 0 (.unary .deref (.reg 4))) -- _121
    | 9 => some (.unary .shared (.unary .deref (.reg 121))) -- _71
    | _ => none
  | 74 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 5))) -- _81
    | _ => none
  | 85 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 6))) -- _90
    | _ => none
  | 98 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]) -- _145
    | 9 => some (.unary .shared (.reg 145)) -- _146
    | 10 => some (.reg 146) -- _99
    | 11 => some (.unary .shared (.unary .deref (.reg 99))) -- _98
    | 12 => some (.unary .slice (.reg 98)) -- _97
    | 27 => some (.unary .shared (.unary .deref (.reg 3))) -- _110
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[3, 4, 5, 6],writes,arguments,observations⟩
def proposed : File
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 9 => .arg 4
  | 71 => .field 0 (.arg 3)
  | 81 => .arg 4
  | 90 => .arg 5
  | 97 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]
  | 98 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]
  | 99 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]
  | 110 => .arg 2
  | 121 => .field 0 (.arg 3)
  | 145 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]
  | 146 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,99,109,117,120,32,109,111,110,111,109,105,97,108,32,112,114,111,100,117,99,116,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper13

namespace rotationStep
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 32 => some (.field 0 (.reg 2)) -- _3
    | 33 => some (.field 1 (.reg 2)) -- _4
    | 34 => some (.field 2 (.reg 2)) -- _5
    | 37 => some (.field 0 (.unary .deref (.reg 4))) -- _6
    | 39 => some (.field 1 (.unary .deref (.reg 4))) -- _7
    | 41 => some (.field 2 (.unary .deref (.reg 4))) -- _8
    | 43 => some (.field 3 (.unary .deref (.reg 4))) -- _9
    | 45 => some (.field 4 (.unary .deref (.reg 4))) -- _10
    | 50 => some (.unary .shared (.unary .deref (.reg 8))) -- _14
    | 52 => some (.reg 3) -- _15
    | 53 => some (.binary .index (.reg 14) (.reg 15)) -- _13
    | _ => none
  | 2 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 13))) -- _12
    | 2 => some (.ret 3) -- _11
    | _ => none
  | 4 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 7))) -- _21
    | 7 => some (.unary .shared (.reg 11)) -- _23
    | 8 => some (.unary .shared (.unary .deref (.reg 23))) -- _22
    | 9 => some (.ret 4) -- _20
    | _ => none
  | 6 => fun
    | 0 => some (.unary .branch (.reg 20)) -- _19
    | _ => none
  | 9 => fun
    | 1 => some (.unary .payload (.reg 19)) -- _27
    | 2 => some (.reg 27) -- _18
    | 4 => some (.field 0 (.reg 18)) -- _16
    | 6 => some (.field 1 (.reg 18)) -- _17
    | _ => none
  | 20 => fun
    | 1 => some (.opaque) -- _28
    | _ => none
  | 23 => fun
    | 3 => some (.size 0) -- _39
    | _ => none
  | 25 => fun
    | 0 => some (.binary .idx (.field 6 (.unary .deref (.reg 6))) (.reg 39)) -- _141
    | 1 => some (.unary .shared (.unary .deref (.reg 141))) -- _38
    | 6 => some (.unary .shared (.field 2 (.unary .deref (.reg 5)))) -- _44
    | 8 => some (.reg 3) -- _45
    | 9 => some (.binary .index (.reg 44) (.reg 45)) -- _43
    | _ => none
  | 27 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 43))) -- _42
    | 1 => some (.unary .shared (.unary .deref (.reg 42))) -- _41
    | 2 => some (.binary .pair (.reg 38) (.reg 41)) -- _37
    | 13 => some (.unary .shared (.unary .deref (.reg 9))) -- _52
    | 18 => some (.unary .shared (.reg 17)) -- _56
    | 19 => some (.unary .shared (.unary .deref (.reg 56))) -- _55
    | 20 => some (.unary .deref (.reg 55)) -- _54
    | _ => none
  | 28 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 54))) -- _53
    | 7 => some (.unary .shared (.field 3 (.unary .deref (.reg 5)))) -- _62
    | 9 => some (.reg 3) -- _63
    | 10 => some (.binary .index (.reg 62) (.reg 63)) -- _61
    | _ => none
  | 29 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 61))) -- _60
    | 1 => some (.unary .shared (.unary .deref (.reg 60))) -- _59
    | 2 => some (.unary .deref (.reg 59)) -- _58
    | _ => none
  | 30 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 58))) -- _57
    | 4 => some (.field 0 (.reg 37)) -- _143
    | 5 => some (.unary .shared (.unary .deref (.reg 143))) -- _66
    | 7 => some (.field 1 (.reg 37)) -- _144
    | 8 => some (.unary .shared (.unary .deref (.reg 144))) -- _67
    | 9 => some (.binary .pair (.reg 66) (.reg 67)) -- _65
    | 14 => some (.unary .shared (.reg 28)) -- _71
    | 17 => some (.field 1 (.opaque)) -- _145
    | 18 => some (.unary .deref (.reg 145)) -- _73
    | 19 => some (.binary .mul (.size 2) (.reg 73)) -- _72
    | 20 => some (.binary .index (.reg 71) (.reg 72)) -- _70
    | _ => none
  | 31 => fun
    | 0 => some (.field 0 (.unary .deref (.reg 70))) -- _146
    | 1 => some (.unary .shared (.unary .deref (.reg 146))) -- _69
    | 5 => some (.unary .shared (.reg 28)) -- _76
    | 8 => some (.field 1 (.opaque)) -- _147
    | 9 => some (.unary .deref (.reg 147)) -- _78
    | 10 => some (.binary .mul (.size 2) (.reg 78)) -- _77
    | 11 => some (.binary .index (.reg 76) (.reg 77)) -- _75
    | _ => none
  | 32 => fun
    | 0 => some (.field 1 (.unary .deref (.reg 75))) -- _148
    | 1 => some (.unary .shared (.unary .deref (.reg 148))) -- _74
    | 2 => some (.binary .pair (.reg 69) (.reg 74)) -- _68
    | 3 => some (.binary .pair (.reg 65) (.reg 68)) -- _64
    | 8 => some (.unary .shared (.field 6 (.unary .deref (.reg 5)))) -- _82
    | 10 => some (.reg 3) -- _83
    | 11 => some (.binary .index (.reg 82) (.reg 83)) -- _81
    | _ => none
  | 33 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 81))) -- _80
    | 1 => some (.unary .shared (.unary .deref (.reg 80))) -- _79
    | 2 => some (.ret 1) -- _49
    | _ => none
  | 34 => fun
    | 0 => some (.unary .mapErr (.reg 49)) -- _48
    | _ => none
  | 35 => fun
    | 0 => some (.unary .branch (.reg 48)) -- _47
    | _ => none
  | 37 => fun
    | 1 => some (.unary .payload (.reg 47)) -- _87
    | 3 => some (.reg 87) -- _46
    | _ => none
  | 59 => fun
    | 11 => some (.unary .shared (.reg 16)) -- _115
    | 12 => some (.unary .shared (.unary .deref (.reg 115))) -- _114
    | 14 => some (.field 7 (.unary .deref (.reg 6))) -- _153
    | 15 => some (.unary .shared (.unary .deref (.reg 153))) -- _116
    | _ => none
  | 63 => fun
    | 2 => some (.reg 10) -- _127
    | 7 => some (.unary .shared (.field 7 (.unary .deref (.reg 5)))) -- _131
    | 9 => some (.reg 3) -- _132
    | 10 => some (.binary .index (.reg 131) (.reg 132)) -- _130
    | _ => none
  | 64 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 130))) -- _129
    | 1 => some (.unary .shared (.unary .deref (.reg 129))) -- _128
    | 2 => some (.ret 2) -- _111
    | _ => none
  | 65 => fun
    | 0 => some (.unary .mapErr (.reg 111)) -- _110
    | _ => none
  | 66 => fun
    | 0 => some (.unary .branch (.reg 110)) -- _109
    | _ => none
  | 68 => fun
    | 1 => some (.unary .payload (.reg 109)) -- _136
    | 2 => some (.reg 136) -- _108
    | _ => none
  | 70 => fun
    | 3 => some (.reg 46) -- _138
    | 5 => some (.reg 108) -- _139
    | 6 => some (.binary .pair (.reg 138) (.reg 139)) -- _137
    | 7 => some (.unary .ok (.reg 137)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .pair (.ret 1) (.ret 2)
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 1 (.arg 1)
  | 5 => .field 2 (.arg 1)
  | 6 => .field 0 (.field 1 (.arg 1))
  | 7 => .field 1 (.field 1 (.arg 1))
  | 8 => .field 2 (.field 1 (.arg 1))
  | 9 => .field 3 (.field 1 (.arg 1))
  | 10 => .field 4 (.field 1 (.arg 1))
  | 11 => .ret 3
  | 12 => .idx (.field 2 (.field 1 (.arg 1))) (.field 0 (.arg 1))
  | 13 => .idx (.field 2 (.field 1 (.arg 1))) (.field 0 (.arg 1))
  | 14 => .field 2 (.field 1 (.arg 1))
  | 15 => .field 0 (.arg 1)
  | 16 => .field 0 (.ret 4)
  | 17 => .field 1 (.ret 4)
  | 18 => .ret 4
  | 19 => .ret 4
  | 20 => .ret 4
  | 21 => .field 1 (.field 1 (.arg 1))
  | 22 => .ret 3
  | 23 => .ret 3
  | 27 => .ret 4
  | 28 => .hole
  | 37 => .pair (.idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)) (.idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1)))
  | 38 => .idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)
  | 39 => .size 0
  | 41 => .idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 42 => .idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 43 => .idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 44 => .field 2 (.field 2 (.arg 1))
  | 45 => .field 0 (.arg 1)
  | 46 => .ret 1
  | 47 => .ret 1
  | 48 => .ret 1
  | 49 => .ret 1
  | 52 => .field 3 (.field 1 (.arg 1))
  | 53 => .field 1 (.ret 4)
  | 54 => .field 1 (.ret 4)
  | 55 => .field 1 (.ret 4)
  | 56 => .field 1 (.ret 4)
  | 57 => .idx (.field 3 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 58 => .idx (.field 3 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 59 => .idx (.field 3 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 60 => .idx (.field 3 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 61 => .idx (.field 3 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 62 => .field 3 (.field 2 (.arg 1))
  | 63 => .field 0 (.arg 1)
  | 64 => .pair (.pair (.idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)) (.idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1)))) (.pair (.field 0 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))) (.field 1 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))))
  | 65 => .pair (.idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)) (.idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1)))
  | 66 => .idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)
  | 67 => .idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 68 => .pair (.field 0 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))) (.field 1 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole)))))
  | 69 => .field 0 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))
  | 70 => .idx (.hole) (.mul (.size 2) (.field 1 (.hole)))
  | 71 => .hole
  | 72 => .mul (.size 2) (.field 1 (.hole))
  | 73 => .field 1 (.hole)
  | 74 => .field 1 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))
  | 75 => .idx (.hole) (.mul (.size 2) (.field 1 (.hole)))
  | 76 => .hole
  | 77 => .mul (.size 2) (.field 1 (.hole))
  | 78 => .field 1 (.hole)
  | 79 => .idx (.field 6 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 80 => .idx (.field 6 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 81 => .idx (.field 6 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 82 => .field 6 (.field 2 (.arg 1))
  | 83 => .field 0 (.arg 1)
  | 87 => .ret 1
  | 108 => .ret 2
  | 109 => .ret 2
  | 110 => .ret 2
  | 111 => .ret 2
  | 114 => .field 0 (.ret 4)
  | 115 => .field 0 (.ret 4)
  | 116 => .field 7 (.field 0 (.field 1 (.arg 1)))
  | 127 => .field 4 (.field 1 (.arg 1))
  | 128 => .idx (.field 7 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 129 => .idx (.field 7 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 130 => .idx (.field 7 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 131 => .field 7 (.field 2 (.arg 1))
  | 132 => .field 0 (.arg 1)
  | 136 => .ret 2
  | 137 => .pair (.ret 1) (.ret 2)
  | 138 => .ret 1
  | 139 => .ret 2
  | 141 => .idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)
  | 143 => .idx (.field 6 (.field 0 (.field 1 (.arg 1)))) (.size 0)
  | 144 => .idx (.field 2 (.field 2 (.arg 1))) (.field 0 (.arg 1))
  | 145 => .field 1 (.hole)
  | 146 => .field 0 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))
  | 147 => .field 1 (.hole)
  | 148 => .field 1 (.idx (.hole) (.mul (.size 2) (.field 1 (.hole))))
  | 153 => .field 7 (.field 0 (.field 1 (.arg 1)))
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end rotationStep

namespace matrixPoint
def writes : Nat → Nat → Option Term
  | 4 => fun
    | 4 => some (.reg 4) -- _13
    | 6 => some (.reg 3) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[3, 4],writes,arguments,observations⟩
def proposed : File
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .arg 3
  | 14 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end matrixPoint


end FormalProof4FHE.HasteBoots.HayateRustSource
