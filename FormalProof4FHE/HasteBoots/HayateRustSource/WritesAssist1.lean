module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist1
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace matrixDigest
def writes : Nat → Nat → Option Term
  | 15 => fun
    | 3 => some (.ret 3) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 3
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end matrixDigest

namespace helper17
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

end helper17

namespace helper18
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 1))) -- _4
    | 6 => some (.unary .shared (.field 1 (.unary .deref (.reg 2)))) -- _6
    | 7 => some (.unary .shared (.unary .deref (.reg 6))) -- _5
    | 8 => some (.ret 1) -- _3
    | _ => none
  | 2 => fun
    | 0 => some (.unary .mapErr (.reg 3)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .ret 1
  | 4 => .arg 0
  | 5 => .field 1 (.arg 1)
  | 6 => .field 1 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper18

namespace helper19
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 1))) -- _4
    | 6 => some (.unary .shared (.field 2 (.unary .deref (.reg 2)))) -- _6
    | 7 => some (.unary .shared (.unary .deref (.reg 6))) -- _5
    | 8 => some (.ret 1) -- _3
    | _ => none
  | 2 => fun
    | 0 => some (.unary .mapErr (.reg 3)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .ret 1
  | 4 => .arg 0
  | 5 => .field 2 (.arg 1)
  | 6 => .field 2 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper19

namespace helper20
def writes : Nat → Nat → Option Term
  | 16 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _19
    | _ => none
  | 35 => fun
    | 1 => some (.reg 4) -- _35
    | _ => none
  | 36 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]) -- _87
    | 9 => some (.unary .shared (.reg 87)) -- _88
    | 10 => some (.reg 88) -- _40
    | 11 => some (.unary .shared (.unary .deref (.reg 40))) -- _39
    | 12 => some (.unary .slice (.reg 39)) -- _38
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[3, 4],writes,arguments,observations⟩
def proposed : File
  | 3 => .arg 2
  | 4 => .arg 3
  | 19 => .arg 2
  | 35 => .arg 3
  | 38 => .bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]
  | 39 => .bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]
  | 40 => .bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]
  | 87 => .bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]
  | 88 => .bytes [72,97,115,116,101,66,111,111,116,115,32,112,97,99,107,101,100,32,114,101,108,97,116,105,111,110,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper20

namespace helper21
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

end helper21

namespace helper22
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 22 => some (.field 0 (.unary .deref (.reg 1))) -- _39
    | 23 => some (.unary .shared (.unary .deref (.reg 39))) -- _6
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 6 => .field 0 (.arg 0)
  | 39 => .field 0 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper22

namespace inputBind
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 24 => some (.unary .shared (.unary .deref (.reg 2))) -- _10
    | 26 => some (.unary .shared (.unary .deref (.reg 3))) -- _11
    | 28 => some (.unary .shared (.unary .deref (.reg 4))) -- _12
    | 30 => some (.unary .shared (.unary .deref (.reg 5))) -- _13
    | _ => none
  | 24 => fun
    | 9 => some (.field 0 (.unary .deref (.reg 2))) -- _67
    | 10 => some (.unary .shared (.unary .deref (.reg 67))) -- _42
    | 12 => some (.field 1 (.unary .deref (.reg 2))) -- _68
    | 13 => some (.unary .shared (.unary .deref (.reg 68))) -- _43
    | 15 => some (.field 2 (.unary .deref (.reg 2))) -- _69
    | 16 => some (.unary .shared (.unary .deref (.reg 69))) -- _44
    | 18 => some (.field 3 (.unary .deref (.reg 2))) -- _70
    | 19 => some (.unary .shared (.unary .deref (.reg 70))) -- _45
    | 21 => some (.field 4 (.unary .deref (.reg 2))) -- _71
    | 22 => some (.unary .shared (.unary .deref (.reg 71))) -- _46
    | 24 => some (.field 5 (.unary .deref (.reg 2))) -- _72
    | 25 => some (.unary .shared (.unary .deref (.reg 72))) -- _47
    | 26 => some (.binary .prepend (.reg 42) (.binary .prepend (.reg 43) (.binary .prepend (.reg 44) (.binary .prepend (.reg 45) (.binary .pair (.reg 46) (.reg 47)))))) -- _41
    | 27 => some (.unary .shared (.reg 41)) -- _40
    | 28 => some (.unary .shared (.unary .deref (.reg 40))) -- _39
    | 29 => some (.unary .slice (.reg 39)) -- _38
    | 30 => some (.ret 2) -- _37
    | _ => none
  | 29 => fun
    | 0 => some (.unary .mapErr (.reg 37)) -- _36
    | _ => none
  | 30 => fun
    | 0 => some (.unary .branch (.reg 36)) -- _35
    | _ => none
  | 32 => fun
    | 1 => some (.unary .payload (.reg 35)) -- _51
    | 3 => some (.reg 51) -- _34
    | _ => none
  | 34 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]) -- _83
    | 9 => some (.unary .shared (.reg 83)) -- _84
    | 10 => some (.reg 84) -- _56
    | 11 => some (.unary .shared (.unary .deref (.reg 56))) -- _55
    | 12 => some (.unary .slice (.reg 55)) -- _54
    | 17 => some (.reg 3) -- _60
    | 20 => some (.reg 34) -- _61
    | 22 => some (.reg 4) -- _62
    | 24 => some (.reg 5) -- _63
    | 26 => some (.reg 6) -- _64
    | 28 => some (.reg 7) -- _65
    | 29 => some (.binary .prepend (.reg 60) (.binary .prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.binary .prepend (.reg 61) (.binary .prepend (.reg 62) (.binary .prepend (.reg 63) (.binary .pair (.reg 64) (.reg 65))))))) -- _59
    | 30 => some (.unary .shared (.reg 59)) -- _58
    | 31 => some (.unary .shared (.unary .deref (.reg 58))) -- _57
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3, 4, 5, 6, 7],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 10 => .arg 1
  | 11 => .arg 2
  | 12 => .arg 3
  | 13 => .arg 4
  | 34 => .ret 2
  | 35 => .ret 2
  | 36 => .ret 2
  | 37 => .ret 2
  | 38 => .prepend (.field 0 (.arg 1)) (.prepend (.field 1 (.arg 1)) (.prepend (.field 2 (.arg 1)) (.prepend (.field 3 (.arg 1)) (.pair (.field 4 (.arg 1)) (.field 5 (.arg 1))))))
  | 39 => .prepend (.field 0 (.arg 1)) (.prepend (.field 1 (.arg 1)) (.prepend (.field 2 (.arg 1)) (.prepend (.field 3 (.arg 1)) (.pair (.field 4 (.arg 1)) (.field 5 (.arg 1))))))
  | 40 => .prepend (.field 0 (.arg 1)) (.prepend (.field 1 (.arg 1)) (.prepend (.field 2 (.arg 1)) (.prepend (.field 3 (.arg 1)) (.pair (.field 4 (.arg 1)) (.field 5 (.arg 1))))))
  | 41 => .prepend (.field 0 (.arg 1)) (.prepend (.field 1 (.arg 1)) (.prepend (.field 2 (.arg 1)) (.prepend (.field 3 (.arg 1)) (.pair (.field 4 (.arg 1)) (.field 5 (.arg 1))))))
  | 42 => .field 0 (.arg 1)
  | 43 => .field 1 (.arg 1)
  | 44 => .field 2 (.arg 1)
  | 45 => .field 3 (.arg 1)
  | 46 => .field 4 (.arg 1)
  | 47 => .field 5 (.arg 1)
  | 51 => .ret 2
  | 54 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]
  | 55 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]
  | 56 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]
  | 57 => .prepend (.arg 2) (.prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.prepend (.ret 2) (.prepend (.arg 3) (.prepend (.arg 4) (.pair (.arg 5) (.arg 6))))))
  | 58 => .prepend (.arg 2) (.prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.prepend (.ret 2) (.prepend (.arg 3) (.prepend (.arg 4) (.pair (.arg 5) (.arg 6))))))
  | 59 => .prepend (.arg 2) (.prepend (.named "algebra::extension::binomial_extension::impl::D#1") (.prepend (.ret 2) (.prepend (.arg 3) (.prepend (.arg 4) (.pair (.arg 5) (.arg 6))))))
  | 60 => .arg 2
  | 61 => .ret 2
  | 62 => .arg 3
  | 63 => .arg 4
  | 64 => .arg 5
  | 65 => .arg 6
  | 67 => .field 0 (.arg 1)
  | 68 => .field 1 (.arg 1)
  | 69 => .field 2 (.arg 1)
  | 70 => .field 3 (.arg 1)
  | 71 => .field 4 (.arg 1)
  | 72 => .field 5 (.arg 1)
  | 83 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]
  | 84 => .bytes [72,97,115,116,101,66,111,111,116,115,32,118,105,114,116,117,97,108,45,105,110,112,117,116,32,107,101,121,32,115,119,105,116,99,104,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end inputBind

namespace knownPoint
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 14 => some (.bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]) -- _40
    | 16 => some (.unary .shared (.reg 40)) -- _41
    | 17 => some (.reg 41) -- _8
    | 18 => some (.unary .shared (.unary .deref (.reg 8))) -- _7
    | 19 => some (.unary .slice (.reg 7)) -- _6
    | 28 => some (.unary .shared (.unary .deref (.reg 2))) -- _16
    | _ => none
  | 19 => fun
    | 6 => some (.unary .shared (.unary .deref (.reg 2))) -- _30
    | 7 => some (.field 0 (.reg 30)) -- _29
    | _ => none
  | 21 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 2))) -- _32
    | 3 => some (.field 1 (.reg 32)) -- _31
    | _ => none
  | 23 => fun
    | 4 => some (.bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]) -- _42
    | 6 => some (.unary .shared (.reg 42)) -- _43
    | 7 => some (.reg 43) -- _35
    | 8 => some (.unary .shared (.unary .deref (.reg 35))) -- _34
    | 9 => some (.unary .slice (.reg 34)) -- _33
    | 10 => some (.ret 3) -- _27
    | _ => none
  | 25 => fun
    | 0 => some (.unary .mapErr (.reg 27)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 3
  | 2 => .arg 1
  | 6 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]
  | 7 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]
  | 8 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]
  | 16 => .arg 1
  | 27 => .ret 3
  | 29 => .field 0 (.arg 1)
  | 30 => .arg 1
  | 31 => .field 1 (.arg 1)
  | 32 => .arg 1
  | 33 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]
  | 34 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]
  | 35 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]
  | 40 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]
  | 41 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,107,110,111,119,110,32,105,110,112,117,116,32,118,49,54]
  | 42 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]
  | 43 => .bytes [99,97,110,111,110,105,99,97,108,32,107,101,121,45,115,119,105,116,99,104,32,118,105,114,116,117,97,108,32,105,110,112,117,116,32,99,104,97,108,108,101,110,103,101,115,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end knownPoint

namespace switchOracles
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 15 => some (.unary .shared (.unary .deref (.reg 1))) -- _9
    | _ => none
  | 16 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 1))) -- _19
    | 8 => some (.unary .shared (.field 2 (.unary .deref (.reg 2)))) -- _23
    | 9 => some (.unary .shared (.unary .deref (.reg 23))) -- _22
    | 10 => some (.unary .deref (.reg 22)) -- _21
    | _ => none
  | 21 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 21))) -- _20
    | 2 => some (.ret 2) -- _18
    | _ => none
  | 23 => fun
    | 0 => some (.unary .ok (.reg 18)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 2
  | 1 => .arg 0
  | 2 => .arg 1
  | 9 => .arg 0
  | 18 => .ret 2
  | 19 => .arg 0
  | 20 => .field 2 (.arg 1)
  | 21 => .field 2 (.arg 1)
  | 22 => .field 2 (.arg 1)
  | 23 => .field 2 (.arg 1)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end switchOracles

namespace stackDigest
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 11 => some (.field 0 (.unary .deref (.reg 1))) -- _40
    | 12 => some (.unary .shared (.unary .deref (.reg 40))) -- _6
    | _ => none
  | 13 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]) -- _44
    | 9 => some (.unary .shared (.reg 44)) -- _45
    | 10 => some (.reg 45) -- _16
    | 11 => some (.unary .shared (.unary .deref (.reg 16))) -- _15
    | 12 => some (.unary .slice (.reg 15)) -- _14
    | _ => none
  | 23 => fun
    | 4 => some (.ret 7) -- _38
    | _ => none
  | 24 => fun
    | 0 => some (.unary .ok (.reg 38)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 7
  | 1 => .arg 0
  | 6 => .field 0 (.arg 0)
  | 14 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]
  | 15 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]
  | 16 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]
  | 38 => .ret 7
  | 40 => .field 0 (.arg 0)
  | 44 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]
  | 45 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,99,116,120,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end stackDigest

namespace slotDigests
def writes : Nat → Nat → Option Term
  | 12 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]) -- _38
    | 9 => some (.unary .shared (.reg 38)) -- _39
    | 10 => some (.reg 39) -- _19
    | 11 => some (.unary .shared (.unary .deref (.reg 19))) -- _18
    | 12 => some (.unary .slice (.reg 18)) -- _17
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 17 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]
  | 18 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]
  | 19 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]
  | 38 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]
  | 39 => .bytes [72,97,115,116,101,66,111,111,116,115,32,83,116,97,99,107,101,100,86,105,114,116,117,97,108,80,99,115,32,115,108,111,116,32,118,49,54]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end slotDigests

namespace helper28
def writes : Nat → Nat → Option Term
  | 85 => fun
    | 4 => some (.field 2 (.unary .deref (.reg 1))) -- _118
    | 5 => some (.unary .shared (.unary .deref (.reg 118))) -- _93
    | 7 => some (.unary .shared (.unary .deref (.reg 2))) -- _94
    | _ => none
  | 94 => fun
    | 7 => some (.field 5 (.unary .deref (.reg 1))) -- _119
    | 8 => some (.unary .shared (.unary .deref (.reg 119))) -- _103
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 93 => .field 2 (.arg 0)
  | 94 => .arg 1
  | 103 => .field 5 (.arg 0)
  | 118 => .field 2 (.arg 0)
  | 119 => .field 5 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper28

namespace knownLoop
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

end knownLoop

namespace extractLoop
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

end extractLoop

namespace directPreflight
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 3))) -- _6
    | _ => none
  | 4 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 4))) -- _8
    | _ => none
  | 23 => fun
    | 7 => some (.bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]) -- _38
    | 9 => some (.unary .shared (.reg 38)) -- _39
    | 10 => some (.reg 39) -- _31
    | 11 => some (.unary .shared (.unary .deref (.reg 31))) -- _30
    | 12 => some (.unary .slice (.reg 30)) -- _29
    | 15 => some (.unary .shared (.reg 4)) -- _33
    | 16 => some (.unary .shared (.unary .deref (.reg 33))) -- _32
    | _ => none
  | 27 => fun
    | 3 => some (.unary .shared (.unary .deref (.reg 2))) -- _35
    | 5 => some (.unary .shared (.unary .deref (.reg 3))) -- _36
    | 7 => some (.unary .shared (.unary .deref (.reg 4))) -- _37
    | 8 => some (.ret 2) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 2
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 6 => .arg 2
  | 8 => .arg 3
  | 29 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]
  | 30 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]
  | 31 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]
  | 32 => .arg 3
  | 33 => .arg 3
  | 35 => .arg 1
  | 36 => .arg 2
  | 37 => .arg 3
  | 38 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]
  | 39 => .bytes [99,97,110,111,110,105,99,97,108,32,109,117,108,116,45,103,107,114,32,101,120,116,101,110,115,105,111,110,32,108,111,111,107,117,112,115,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end directPreflight


end FormalProof4FHE.HasteBoots.HayateRustSource
