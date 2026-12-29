module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist4
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainCube
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.field 0 (.reg 2)) -- _3
    | 9 => some (.field 0 (.reg 1)) -- _10
    | 10 => some (.unary .shared (.unary .deref (.reg 10))) -- _7
    | 11 => some (.unary .shared (.unary .deref (.reg 7))) -- _6
    | 12 => some (.unary .deref (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 5))) -- _4
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _8
    | 4 => some (.field 1 (.reg 1)) -- _11
    | 5 => some (.field 5 (.unary .deref (.reg 11))) -- _9
    | 6 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 0 (.arg 0)
  | 5 => .field 0 (.arg 0)
  | 6 => .field 0 (.arg 0)
  | 7 => .field 0 (.arg 0)
  | 8 => .field 0 (.arg 1)
  | 9 => .field 5 (.field 1 (.arg 0))
  | 10 => .field 0 (.arg 0)
  | 11 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end plainCube

namespace variableStep
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 10 => some (.bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]) -- _32
    | 12 => some (.unary .shared (.reg 32)) -- _33
    | 13 => some (.reg 33) -- _9
    | 14 => some (.unary .shared (.unary .deref (.reg 9))) -- _8
    | 15 => some (.unary .slice (.reg 8)) -- _7
    | _ => none
  | 2 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]) -- _34
    | 9 => some (.unary .shared (.reg 34)) -- _35
    | 10 => some (.reg 35) -- _20
    | 11 => some (.unary .shared (.unary .deref (.reg 20))) -- _19
    | 12 => some (.unary .slice (.reg 19)) -- _18
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 7 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]
  | 8 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]
  | 9 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]
  | 18 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]
  | 19 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]
  | 20 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]
  | 32 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]
  | 33 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,112,111,108,121,110,111,109,105,97,108,32,118,49]
  | 34 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]
  | 35 => .bytes [76,105,102,116,87,72,73,82,32,115,112,97,114,115,101,32,66,97,116,99,104,70,111,108,100,32,118,97,114,105,97,98,108,101,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end variableStep

namespace liftCube
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.field 0 (.reg 2)) -- _3
    | 9 => some (.field 0 (.reg 1)) -- _10
    | 10 => some (.unary .shared (.unary .deref (.reg 10))) -- _7
    | 11 => some (.unary .shared (.unary .deref (.reg 7))) -- _6
    | 12 => some (.unary .deref (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 5))) -- _4
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _8
    | 4 => some (.field 1 (.reg 1)) -- _11
    | 5 => some (.field 5 (.field 3 (.unary .deref (.reg 11)))) -- _9
    | 6 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 0 (.arg 0)
  | 5 => .field 0 (.arg 0)
  | 6 => .field 0 (.arg 0)
  | 7 => .field 0 (.arg 0)
  | 8 => .field 0 (.arg 1)
  | 9 => .field 5 (.field 3 (.field 1 (.arg 0)))
  | 10 => .field 0 (.arg 0)
  | 11 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end liftCube

namespace hiddenCube
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.field 0 (.reg 2)) -- _3
    | 9 => some (.field 0 (.reg 1)) -- _10
    | 10 => some (.unary .shared (.unary .deref (.reg 10))) -- _7
    | 11 => some (.unary .shared (.unary .deref (.reg 7))) -- _6
    | 12 => some (.unary .deref (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 5))) -- _4
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _8
    | 4 => some (.field 1 (.reg 1)) -- _11
    | 5 => some (.field 5 (.field 3 (.unary .deref (.reg 11)))) -- _9
    | 6 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .field 0 (.arg 1)
  | 4 => .field 0 (.arg 0)
  | 5 => .field 0 (.arg 0)
  | 6 => .field 0 (.arg 0)
  | 7 => .field 0 (.arg 0)
  | 8 => .field 0 (.arg 1)
  | 9 => .field 5 (.field 3 (.field 1 (.arg 0)))
  | 10 => .field 0 (.arg 0)
  | 11 => .field 1 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end hiddenCube

namespace plainContext
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 8 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]) -- _12
    | 10 => some (.unary .shared (.reg 12)) -- _13
    | 11 => some (.reg 13) -- _7
    | 12 => some (.unary .shared (.unary .deref (.reg 7))) -- _6
    | 13 => some (.unary .slice (.reg 6)) -- _5
    | _ => none
  | 2 => fun
    | 5 => some (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) -- _8
    | _ => none
  | 4 => fun
    | 1 => some (.reg 1) -- _11
    | 2 => some (.binary .prepend (.reg 5) (.binary .prepend (.reg 8) (.binary .pair (.size 6) (.reg 11)))) -- _4
    | 3 => some (.unary .shared (.reg 4)) -- _3
    | 4 => some (.unary .shared (.unary .deref (.reg 3))) -- _2
    | 6 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .prepend (.bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]) (.prepend (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) (.pair (.size 6) (.arg 0)))
  | 3 => .prepend (.bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]) (.prepend (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) (.pair (.size 6) (.arg 0)))
  | 4 => .prepend (.bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]) (.prepend (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) (.pair (.size 6) (.arg 0)))
  | 5 => .bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]
  | 6 => .bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]
  | 7 => .bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]
  | 8 => .bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]
  | 11 => .arg 0
  | 12 => .bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]
  | 13 => .bytes [72,97,115,116,101,66,111,111,116,115,32,87,72,73,82,32,112,97,114,97,109,101,116,101,114,115,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end plainContext

namespace helper69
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

end helper69

namespace helper70
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 66 => some (.unary .shared (.field 3 (.unary .deref (.reg 1)))) -- _8
    | 69 => some (.unary .shared (.unary .deref (.reg 8))) -- _10
    | 70 => some (.unary .roundCount (.reg 10)) -- _9
    | _ => none
  | 2 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _12
    | 3 => some (.unary .length (.reg 12)) -- _11
    | _ => none
  | 5 => fun
    | 2 => some (.reg 11) -- _14
    | _ => none
  | 42 => fun
    | 4 => some (.unary .shared (.unary .deref (.reg 4))) -- _67
    | 9 => some (.unary .shared (.field 3 (.unary .deref (.reg 5)))) -- _71
    | 10 => some (.unary .shared (.unary .deref (.reg 71))) -- _70
    | 11 => some (.unary .deref (.reg 70)) -- _69
    | _ => none
  | 44 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 69))) -- _68
    | 5 => some (.unary .shared (.field 4 (.unary .deref (.reg 5)))) -- _75
    | 6 => some (.unary .shared (.unary .deref (.reg 75))) -- _74
    | 7 => some (.unary .deref (.reg 74)) -- _73
    | _ => none
  | 45 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 73))) -- _72
    | 2 => some (.field 2 (.unary .deref (.reg 1))) -- _76
    | 3 => some (.ret 30) -- _66
    | _ => none
  | 46 => fun
    | 0 => some (.unary .branch (.reg 66)) -- _65
    | _ => none
  | 48 => fun
    | 1 => some (.unary .payload (.reg 65)) -- _80
    | 2 => some (.reg 80) -- _64
    | 8 => some (.field 2 (.reg 64)) -- _63
    | _ => none
  | 96 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _140
    | 4 => some (.ret 1) -- _139
    | _ => none
  | 100 => fun
    | 5 => some (.unary .shared (.reg 139)) -- _145
    | 6 => some (.unary .shared (.unary .deref (.reg 145))) -- _144
    | 8 => some (.unary .shared (.unary .deref (.reg 3))) -- _146
    | 13 => some (.unary .shared (.field 0 (.unary .deref (.reg 5)))) -- _150
    | 14 => some (.unary .shared (.unary .deref (.reg 150))) -- _149
    | 15 => some (.unary .deref (.reg 149)) -- _148
    | _ => none
  | 101 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 148))) -- _147
    | 5 => some (.unary .shared (.field 1 (.unary .deref (.reg 5)))) -- _154
    | 6 => some (.unary .shared (.unary .deref (.reg 154))) -- _153
    | 7 => some (.unary .deref (.reg 153)) -- _152
    | _ => none
  | 102 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 152))) -- _151
    | 5 => some (.unary .shared (.field 2 (.unary .deref (.reg 5)))) -- _158
    | 6 => some (.unary .shared (.unary .deref (.reg 158))) -- _157
    | 7 => some (.unary .deref (.reg 157)) -- _156
    | _ => none
  | 103 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 156))) -- _155
    | _ => none
  | 108 => fun
    | 7 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]) -- _995
    | 9 => some (.unary .shared (.reg 995)) -- _996
    | 10 => some (.reg 996) -- _168
    | 11 => some (.unary .shared (.unary .deref (.reg 168))) -- _167
    | 12 => some (.unary .slice (.reg 167)) -- _166
    | _ => none
  | 112 => fun
    | 9 => some (.bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]) -- _997
    | 11 => some (.unary .shared (.reg 997)) -- _998
    | 12 => some (.reg 998) -- _183
    | 13 => some (.unary .shared (.unary .deref (.reg 183))) -- _182
    | 14 => some (.unary .slice (.reg 182)) -- _181
    | 16 => some (.ret 4) -- _179
    | _ => none
  | 117 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]) -- _999
    | 9 => some (.unary .shared (.reg 999)) -- _1000
    | 10 => some (.reg 1000) -- _190
    | 11 => some (.unary .shared (.unary .deref (.reg 190))) -- _189
    | 12 => some (.unary .slice (.reg 189)) -- _188
    | 15 => some (.unary .shared (.field 3 (.unary .deref (.reg 5)))) -- _192
    | 16 => some (.unary .shared (.unary .deref (.reg 192))) -- _191
    | _ => none
  | 120 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]) -- _1001
    | 9 => some (.unary .shared (.reg 1001)) -- _1002
    | 10 => some (.reg 1002) -- _197
    | 11 => some (.unary .shared (.unary .deref (.reg 197))) -- _196
    | 12 => some (.unary .slice (.reg 196)) -- _195
    | 14 => some (.ret 6) -- _193
    | _ => none
  | 124 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]) -- _1003
    | 9 => some (.unary .shared (.reg 1003)) -- _1004
    | 10 => some (.reg 1004) -- _232
    | 11 => some (.unary .shared (.unary .deref (.reg 232))) -- _231
    | 12 => some (.unary .slice (.reg 231)) -- _230
    | 15 => some (.unary .shared (.field 4 (.unary .deref (.reg 5)))) -- _234
    | 16 => some (.unary .shared (.unary .deref (.reg 234))) -- _233
    | _ => none
  | 133 => fun
    | 2 => some (.unary .shared (.field 13 (.unary .deref (.reg 5)))) -- _283
    | _ => none
  | 134 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]) -- _1005
    | 9 => some (.unary .shared (.reg 1005)) -- _1006
    | 10 => some (.reg 1006) -- _221
    | 11 => some (.unary .shared (.unary .deref (.reg 221))) -- _220
    | 12 => some (.unary .slice (.reg 220)) -- _219
    | _ => none
  | 135 => fun
    | 10 => some (.bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]) -- _1007
    | 12 => some (.unary .shared (.reg 1007)) -- _1008
    | 13 => some (.reg 1008) -- _216
    | 14 => some (.unary .shared (.unary .deref (.reg 216))) -- _215
    | 15 => some (.unary .slice (.reg 215)) -- _214
    | _ => none
  | 146 => fun
    | 4 => some (.reg 63) -- _287
    | 6 => some (.ret 10) -- _285
    | _ => none
  | 150 => fun
    | 1 => some (.unary .discriminant (.reg 6)) -- _288
    | _ => none
  | 154 => fun
    | 9 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]) -- _1009
    | 11 => some (.unary .shared (.reg 1009)) -- _1010
    | 12 => some (.reg 1010) -- _294
    | 13 => some (.unary .shared (.unary .deref (.reg 294))) -- _293
    | 14 => some (.unary .slice (.reg 293)) -- _292
    | _ => none
  | 160 => fun
    | 1 => some (.unary .shared (.field 13 (.unary .deref (.reg 5)))) -- _297
    | 2 => some (.unary .discriminant (.unary .deref (.reg 297))) -- _298
    | _ => none
  | 163 => fun
    | 9 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]) -- _1011
    | 11 => some (.unary .shared (.reg 1011)) -- _1012
    | 12 => some (.reg 1012) -- _304
    | 13 => some (.unary .shared (.unary .deref (.reg 304))) -- _303
    | 14 => some (.unary .slice (.reg 303)) -- _302
    | _ => none
  | 166 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]) -- _1013
    | 9 => some (.unary .shared (.reg 1013)) -- _1014
    | 10 => some (.reg 1014) -- _264
    | 11 => some (.unary .shared (.unary .deref (.reg 264))) -- _263
    | 12 => some (.unary .slice (.reg 263)) -- _262
    | _ => none
  | 169 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]) -- _1015
    | 9 => some (.unary .shared (.reg 1015)) -- _1016
    | 10 => some (.reg 1016) -- _311
    | 11 => some (.unary .shared (.unary .deref (.reg 311))) -- _310
    | 12 => some (.unary .slice (.reg 310)) -- _309
    | 14 => some (.ret 14) -- _307
    | _ => none
  | 171 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]) -- _1017
    | 9 => some (.unary .shared (.reg 1017)) -- _1018
    | 10 => some (.reg 1018) -- _316
    | 11 => some (.unary .shared (.unary .deref (.reg 316))) -- _315
    | 12 => some (.unary .slice (.reg 315)) -- _314
    | 14 => some (.ret 15) -- _312
    | _ => none
  | 175 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]) -- _1019
    | 9 => some (.unary .shared (.reg 1019)) -- _1020
    | 10 => some (.reg 1020) -- _278
    | 11 => some (.unary .shared (.unary .deref (.reg 278))) -- _277
    | 12 => some (.unary .slice (.reg 277)) -- _276
    | _ => none
  | 183 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 4))) -- _337
    | 7 => some (.unary .shared (.field 3 (.unary .deref (.reg 5)))) -- _341
    | 8 => some (.unary .shared (.unary .deref (.reg 341))) -- _340
    | 9 => some (.unary .deref (.reg 340)) -- _339
    | _ => none
  | 186 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 339))) -- _338
    | 5 => some (.unary .shared (.field 4 (.unary .deref (.reg 5)))) -- _345
    | 6 => some (.unary .shared (.unary .deref (.reg 345))) -- _344
    | 7 => some (.unary .deref (.reg 344)) -- _343
    | _ => none
  | 188 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 343))) -- _342
    | 5 => some (.unary .shared (.reg 285)) -- _349
    | 6 => some (.unary .shared (.unary .deref (.reg 349))) -- _348
    | 7 => some (.unary .deref (.reg 348)) -- _347
    | _ => none
  | 190 => fun
    | 10 => some (.bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]) -- _1021
    | 12 => some (.unary .shared (.reg 1021)) -- _1022
    | 13 => some (.reg 1022) -- _335
    | 14 => some (.unary .shared (.unary .deref (.reg 335))) -- _334
    | 15 => some (.unary .slice (.reg 334)) -- _333
    | _ => none
  | 191 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 347))) -- _346
    | 2 => some (.reg 307) -- _350
    | 4 => some (.reg 312) -- _351
    | 7 => some (.unary .shared (.field 13 (.unary .deref (.reg 5)))) -- _353
    | 8 => some (.unary .shared (.unary .deref (.reg 353))) -- _352
    | 10 => some (.reg 6) -- _354
    | 15 => some (.unary .shared (.field 5 (.unary .deref (.reg 5)))) -- _358
    | 16 => some (.unary .shared (.unary .deref (.reg 358))) -- _357
    | 17 => some (.unary .deref (.reg 357)) -- _356
    | _ => none
  | 193 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 356))) -- _355
    | 30 => some (.ret 31) -- _336
    | _ => none
  | 195 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 8))) -- _374
    | 4 => some (.ret 18) -- _373
    | _ => none
  | 196 => fun
    | 3 => some (.unary .shared (.field 2 (.unary .deref (.reg 8)))) -- _377
    | 4 => some (.binary .index (.reg 377) (.size 0)) -- _376
    | _ => none
  | 197 => fun
    | 0 => some (.unary .deref (.reg 376)) -- _375
    | 10 => some (.unary .shared (.field 6 (.unary .deref (.reg 5)))) -- _385
    | 11 => some (.unary .shared (.unary .deref (.reg 385))) -- _384
    | 12 => some (.unary .deref (.reg 384)) -- _383
    | _ => none
  | 198 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 383))) -- _382
    | 2 => some (.reg 336) -- _386
    | 4 => some (.reg 375) -- _387
    | 5 => some (.ret 19) -- _380
    | _ => none
  | 199 => fun
    | 0 => some (.unary .branch (.reg 380)) -- _379
    | _ => none
  | 201 => fun
    | 1 => some (.unary .payload (.reg 379)) -- _391
    | 3 => some (.reg 391) -- _378
    | _ => none
  | 203 => fun
    | 3 => some (.reg 378) -- _393
    | 5 => some (.field 0 (.unary .deref (.reg 8))) -- _394
    | 7 => some (.reg 9) -- _395
    | 9 => some (.ret 32) -- _392
    | _ => none
  | 220 => fun
    | 29 => some (.unary .shared (.field 9 (.unary .deref (.reg 5)))) -- _433
    | 30 => some (.unary .shared (.unary .deref (.reg 433))) -- _432
    | 31 => some (.unary .deref (.reg 432)) -- _431
    | _ => none
  | 221 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 431))) -- _430
    | 5 => some (.unary .shared (.field 2 (.unary .deref (.reg 8)))) -- _437
    | 6 => some (.unary .shared (.unary .deref (.reg 437))) -- _436
    | 7 => some (.unary .deref (.reg 436)) -- _435
    | _ => none
  | 222 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 435))) -- _434
    | 2 => some (.field 8 (.unary .deref (.reg 8))) -- _438
    | 4 => some (.unary .shared (.unary .deref (.reg 8))) -- _439
    | _ => none
  | 223 => fun
    | 9 => some (.reg 392) -- _449
    | 12 => some (.ret 20) -- _429
    | _ => none
  | 224 => fun
    | 0 => some (.unary .branch (.reg 429)) -- _428
    | _ => none
  | 226 => fun
    | 1 => some (.unary .payload (.reg 428)) -- _454
    | 2 => some (.reg 454) -- _427
    | _ => none
  | 228 => fun
    | 7 => some (.bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]) -- _1023
    | 9 => some (.unary .shared (.reg 1023)) -- _1024
    | 10 => some (.reg 1024) -- _459
    | 11 => some (.unary .shared (.unary .deref (.reg 459))) -- _458
    | 12 => some (.unary .slice (.reg 458)) -- _457
    | 15 => some (.unary .shared (.field 10 (.unary .deref (.reg 5)))) -- _461
    | 16 => some (.unary .shared (.unary .deref (.reg 461))) -- _460
    | _ => none
  | 232 => fun
    | 5 => some (.field 7 (.unary .deref (.reg 8))) -- _465
    | 7 => some (.field 12 (.unary .deref (.reg 5))) -- _466
    | _ => none
  | 252 => fun
    | 2 => some (.reg 9) -- _509
    | _ => none
  | 254 => fun
    | 2 => some (.unary .shared (.field 11 (.unary .deref (.reg 5)))) -- _511
    | _ => none
  | 255 => fun
    | 5 => some (.unary .shared (.reg 373)) -- _874
    | 6 => some (.unary .shared (.unary .deref (.reg 874))) -- _873
    | _ => none
  | 261 => fun
    | 3 => some (.unary .shared (.field 11 (.unary .deref (.reg 5)))) -- _889
    | 4 => some (.unary .shared (.unary .deref (.reg 889))) -- _888
    | 15 => some (.ret 24) -- _872
    | _ => none
  | 264 => fun
    | 0 => some (.unary .branch (.reg 872)) -- _871
    | _ => none
  | 270 => fun
    | 1 => some (.unary .payload (.reg 871)) -- _898
    | 2 => some (.reg 898) -- _870
    | 8 => some (.unary .shared (.field 0 (.unary .deref (.reg 870)))) -- _903
    | 9 => some (.unary .shared (.unary .deref (.reg 903))) -- _902
    | 10 => some (.unary .deref (.reg 902)) -- _901
    | _ => none
  | 274 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 901))) -- _900
    | _ => none
  | 278 => fun
    | 11 => some (.unary .shared (.field 1 (.reg 427))) -- _914
    | 12 => some (.unary .shared (.unary .deref (.reg 914))) -- _913
    | 13 => some (.unary .deref (.reg 913)) -- _912
    | _ => none
  | 282 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 912))) -- _911
    | 5 => some (.unary .shared (.field 10 (.unary .deref (.reg 5)))) -- _918
    | 6 => some (.unary .shared (.unary .deref (.reg 918))) -- _917
    | 7 => some (.unary .deref (.reg 917)) -- _916
    | _ => none
  | 284 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 916))) -- _915
    | 2 => some (.field 5 (.unary .deref (.reg 8))) -- _919
    | 3 => some (.ret 33) -- _899
    | _ => none
  | 295 => fun
    | 6 => some (.reg 7) -- _924
    | _ => none
  | 300 => fun
    | 3 => some (.ret 34) -- _923
    | _ => none
  | 305 => fun
    | 1 => some (.unary .branch (.reg 923)) -- _922
    | _ => none
  | 315 => fun
    | 1 => some (.unary .payload (.reg 922)) -- _933
    | 2 => some (.reg 933) -- _921
    | _ => none
  | 338 => fun
    | 3 => some (.unary .shared (.reg 427)) -- _942
    | 4 => some (.unary .shared (.unary .deref (.reg 942))) -- _941
    | 9 => some (.unary .shared (.field 10 (.unary .deref (.reg 5)))) -- _946
    | 10 => some (.unary .shared (.unary .deref (.reg 946))) -- _945
    | 11 => some (.unary .deref (.reg 945)) -- _944
    | _ => none
  | 342 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 944))) -- _943
    | 2 => some (.field 5 (.unary .deref (.reg 8))) -- _947
    | 7 => some (.unary .shared (.reg 921)) -- _951
    | 8 => some (.unary .shared (.unary .deref (.reg 951))) -- _950
    | 9 => some (.unary .deref (.reg 950)) -- _949
    | _ => none
  | 348 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 949))) -- _948
    | 2 => some (.reg 179) -- _952
    | 4 => some (.reg 307) -- _953
    | 6 => some (.reg 193) -- _954
    | 8 => some (.reg 312) -- _955
    | _ => none
  | 355 => fun
    | 5 => some (.ret 26) -- _573
    | _ => none
  | 357 => fun
    | 6 => some (.unary .shared (.reg 139)) -- _568
    | 7 => some (.unary .shared (.unary .deref (.reg 568))) -- _567
    | _ => none
  | 360 => fun
    | 1 => some (.ret 35) -- _940
    | _ => none
  | 375 => fun
    | 2 => some (.reg 285) -- _966
    | 3 => some (.unary .ok (.reg 966)) -- _0
    | _ => none
  | 410 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]) -- _1025
    | 9 => some (.unary .shared (.reg 1025)) -- _1026
    | 10 => some (.reg 1026) -- _628
    | 11 => some (.unary .shared (.unary .deref (.reg 628))) -- _627
    | 12 => some (.unary .slice (.reg 627)) -- _626
    | _ => none
  | 417 => fun
    | 7 => some (.bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]) -- _1027
    | 9 => some (.unary .shared (.reg 1027)) -- _1028
    | 10 => some (.reg 1028) -- _638
    | 11 => some (.unary .shared (.unary .deref (.reg 638))) -- _637
    | 12 => some (.unary .slice (.reg 637)) -- _636
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 3, 4, 5, 6, 7],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 10
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 8 => .field 3 (.arg 0)
  | 9 => .length (.field 2 (.field 3 (.arg 0)))
  | 10 => .field 3 (.arg 0)
  | 11 => .length (.arg 2)
  | 12 => .arg 2
  | 14 => .length (.arg 2)
  | 63 => .field 2 (.ret 30)
  | 64 => .ret 30
  | 65 => .ret 30
  | 66 => .ret 30
  | 67 => .arg 3
  | 68 => .field 3 (.arg 4)
  | 69 => .field 3 (.arg 4)
  | 70 => .field 3 (.arg 4)
  | 71 => .field 3 (.arg 4)
  | 72 => .field 4 (.arg 4)
  | 73 => .field 4 (.arg 4)
  | 74 => .field 4 (.arg 4)
  | 75 => .field 4 (.arg 4)
  | 76 => .field 2 (.arg 0)
  | 80 => .ret 30
  | 139 => .ret 1
  | 140 => .arg 0
  | 144 => .ret 1
  | 145 => .ret 1
  | 146 => .arg 2
  | 147 => .field 0 (.arg 4)
  | 148 => .field 0 (.arg 4)
  | 149 => .field 0 (.arg 4)
  | 150 => .field 0 (.arg 4)
  | 151 => .field 1 (.arg 4)
  | 152 => .field 1 (.arg 4)
  | 153 => .field 1 (.arg 4)
  | 154 => .field 1 (.arg 4)
  | 155 => .field 2 (.arg 4)
  | 156 => .field 2 (.arg 4)
  | 157 => .field 2 (.arg 4)
  | 158 => .field 2 (.arg 4)
  | 166 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]
  | 167 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]
  | 168 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]
  | 179 => .ret 4
  | 181 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]
  | 182 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]
  | 183 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]
  | 188 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]
  | 189 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]
  | 190 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]
  | 191 => .field 3 (.arg 4)
  | 192 => .field 3 (.arg 4)
  | 193 => .ret 6
  | 195 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]
  | 196 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]
  | 197 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]
  | 214 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]
  | 215 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]
  | 216 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]
  | 219 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]
  | 220 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]
  | 221 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]
  | 230 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]
  | 231 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]
  | 232 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]
  | 233 => .field 4 (.arg 4)
  | 234 => .field 4 (.arg 4)
  | 262 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]
  | 263 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]
  | 264 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]
  | 276 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]
  | 277 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]
  | 278 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]
  | 283 => .field 13 (.arg 4)
  | 285 => .ret 10
  | 287 => .field 2 (.ret 30)
  | 288 => .arg 5
  | 292 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]
  | 293 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]
  | 294 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]
  | 297 => .field 13 (.arg 4)
  | 298 => .field 13 (.arg 4)
  | 302 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]
  | 303 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]
  | 304 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]
  | 307 => .ret 14
  | 309 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]
  | 310 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]
  | 311 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]
  | 312 => .ret 15
  | 314 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]
  | 315 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]
  | 316 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]
  | 333 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]
  | 334 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]
  | 335 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]
  | 336 => .ret 31
  | 337 => .arg 3
  | 338 => .field 3 (.arg 4)
  | 339 => .field 3 (.arg 4)
  | 340 => .field 3 (.arg 4)
  | 341 => .field 3 (.arg 4)
  | 342 => .field 4 (.arg 4)
  | 343 => .field 4 (.arg 4)
  | 344 => .field 4 (.arg 4)
  | 345 => .field 4 (.arg 4)
  | 346 => .ret 10
  | 347 => .ret 10
  | 348 => .ret 10
  | 349 => .ret 10
  | 350 => .ret 14
  | 351 => .ret 15
  | 352 => .field 13 (.arg 4)
  | 353 => .field 13 (.arg 4)
  | 354 => .arg 5
  | 355 => .field 5 (.arg 4)
  | 356 => .field 5 (.arg 4)
  | 357 => .field 5 (.arg 4)
  | 358 => .field 5 (.arg 4)
  | 373 => .ret 18
  | 374 => .field 3 (.arg 0)
  | 375 => .field 0 (.field 2 (.field 3 (.arg 0)))
  | 376 => .field 0 (.field 2 (.field 3 (.arg 0)))
  | 377 => .field 2 (.field 3 (.arg 0))
  | 378 => .ret 19
  | 379 => .ret 19
  | 380 => .ret 19
  | 382 => .field 6 (.arg 4)
  | 383 => .field 6 (.arg 4)
  | 384 => .field 6 (.arg 4)
  | 385 => .field 6 (.arg 4)
  | 386 => .ret 31
  | 387 => .field 0 (.field 2 (.field 3 (.arg 0)))
  | 391 => .ret 19
  | 392 => .ret 32
  | 393 => .ret 19
  | 394 => .field 0 (.field 3 (.arg 0))
  | 395 => .length (.field 2 (.field 3 (.arg 0)))
  | 427 => .ret 20
  | 428 => .ret 20
  | 429 => .ret 20
  | 430 => .field 9 (.arg 4)
  | 431 => .field 9 (.arg 4)
  | 432 => .field 9 (.arg 4)
  | 433 => .field 9 (.arg 4)
  | 434 => .field 2 (.field 3 (.arg 0))
  | 435 => .field 2 (.field 3 (.arg 0))
  | 436 => .field 2 (.field 3 (.arg 0))
  | 437 => .field 2 (.field 3 (.arg 0))
  | 438 => .field 8 (.field 3 (.arg 0))
  | 439 => .field 3 (.arg 0)
  | 449 => .ret 32
  | 454 => .ret 20
  | 457 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 458 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 459 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 460 => .field 10 (.arg 4)
  | 461 => .field 10 (.arg 4)
  | 465 => .field 7 (.field 3 (.arg 0))
  | 466 => .field 12 (.arg 4)
  | 509 => .length (.field 2 (.field 3 (.arg 0)))
  | 511 => .field 11 (.arg 4)
  | 567 => .ret 1
  | 568 => .ret 1
  | 573 => .ret 26
  | 626 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 627 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 628 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 636 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 637 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 638 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 870 => .ret 24
  | 871 => .ret 24
  | 872 => .ret 24
  | 873 => .ret 18
  | 874 => .ret 18
  | 888 => .field 11 (.arg 4)
  | 889 => .field 11 (.arg 4)
  | 898 => .ret 24
  | 899 => .ret 33
  | 900 => .field 0 (.ret 24)
  | 901 => .field 0 (.ret 24)
  | 902 => .field 0 (.ret 24)
  | 903 => .field 0 (.ret 24)
  | 911 => .field 1 (.ret 20)
  | 912 => .field 1 (.ret 20)
  | 913 => .field 1 (.ret 20)
  | 914 => .field 1 (.ret 20)
  | 915 => .field 10 (.arg 4)
  | 916 => .field 10 (.arg 4)
  | 917 => .field 10 (.arg 4)
  | 918 => .field 10 (.arg 4)
  | 919 => .field 5 (.field 3 (.arg 0))
  | 921 => .ret 34
  | 922 => .ret 34
  | 923 => .ret 34
  | 924 => .arg 6
  | 933 => .ret 34
  | 940 => .ret 35
  | 941 => .ret 20
  | 942 => .ret 20
  | 943 => .field 10 (.arg 4)
  | 944 => .field 10 (.arg 4)
  | 945 => .field 10 (.arg 4)
  | 946 => .field 10 (.arg 4)
  | 947 => .field 5 (.field 3 (.arg 0))
  | 948 => .ret 34
  | 949 => .ret 34
  | 950 => .ret 34
  | 951 => .ret 34
  | 952 => .ret 4
  | 953 => .ret 14
  | 954 => .ret 6
  | 955 => .ret 15
  | 966 => .ret 10
  | 995 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]
  | 996 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,118,51]
  | 997 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]
  | 998 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97]
  | 999 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]
  | 1000 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115]
  | 1001 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]
  | 1002 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,97,108,112,104,97,32,114,111,117,110,100,32,50]
  | 1003 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]
  | 1004 => .bytes [76,105,102,116,87,72,73,82,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,114,111,117,110,100,32,50]
  | 1005 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]
  | 1006 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,98,97,116,99,104,32,68,69,69,80,32,101,118,97,108,115,32,118,50]
  | 1007 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]
  | 1008 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,97,108,112,104,97,32,118,49]
  | 1009 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]
  | 1010 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,98,108,105,110,100,101,100,32,121,95,101,118,97,108,95,111,116,112,32,118,49]
  | 1011 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]
  | 1012 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,99,111,109,98,105,110,101,100,32,116,97,105,108,32,118,49]
  | 1013 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]
  | 1014 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,109,97,115,107,32,99,111,109,109,105,116,32,118,51]
  | 1015 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]
  | 1016 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97]
  | 1017 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]
  | 1018 => .bytes [76,105,102,116,87,72,73,82,32,68,69,69,80,32,98,97,116,99,104,32,103,97,109,109,97,32,114,111,117,110,100,32,50]
  | 1019 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]
  | 1020 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,90,75,32,66,69,69,80,32,101,120,116,114,97,32,109,97,115,107,32,100,101,101,112,32,101,118,97,108,115,32,118,49]
  | 1021 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]
  | 1022 => .bytes [76,105,102,116,87,72,73,82,32,66,69,69,80,32,101,120,116,114,97,32,68,69,69,80,32,103,97,109,109,97,32,118,49]
  | 1023 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 1024 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 1025 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 1026 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,116,97,105,108,32,118,49]
  | 1027 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | 1028 => .bytes [76,105,102,116,87,72,73,82,32,86,69,73,76,32,50,48,50,54,45,52,52,56,32,98,97,116,99,104,32,122]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper70

namespace commitRoots
def writes : Nat → Nat → Option Term
  | 12 => fun
    | 3 => some (.reg 1) -- _21
    | _ => none
  | 13 => fun
    | 1 => some (.unary .shared (.unary .deref (.reg 2))) -- _22
    | _ => none
  | 14 => fun
    | 1 => some (.unary .shared (.unary .deref (.reg 2))) -- _32
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 21 => .arg 0
  | 22 => .arg 1
  | 32 => .arg 1
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end commitRoots

namespace quadraticSteps
def writes : Nat → Nat → Option Term
  | 21 => fun
    | 7 => some (.bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]) -- _57
    | 9 => some (.unary .shared (.reg 57)) -- _58
    | 10 => some (.reg 58) -- _34
    | 11 => some (.unary .shared (.unary .deref (.reg 34))) -- _33
    | 12 => some (.unary .slice (.reg 33)) -- _32
    | _ => none
  | 23 => fun
    | 7 => some (.bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]) -- _59
    | 9 => some (.unary .shared (.reg 59)) -- _60
    | 10 => some (.reg 60) -- _47
    | 11 => some (.unary .shared (.unary .deref (.reg 47))) -- _46
    | 12 => some (.unary .slice (.reg 46)) -- _45
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 32 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 33 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 34 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 45 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]
  | 46 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]
  | 47 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]
  | 57 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 58 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,112,111,108,121,32,118,49]
  | 59 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]
  | 60 => .bytes [87,72,73,82,32,115,117,109,99,104,101,99,107,32,97,108,112,104,97,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end quadraticSteps

namespace helper73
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

end helper73

namespace proofOfWork
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 3 => some (.reg 2) -- _5
    | _ => none
  | 1 => fun
    | 2 => some (.reg 3) -- _7
    | 3 => some (.binary .unequal (.reg 7) (.size 0)) -- _6
    | _ => none
  | 2 => fun
    | 9 => some (.bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]) -- _53
    | 11 => some (.unary .shared (.reg 53)) -- _54
    | 12 => some (.reg 54) -- _15
    | 13 => some (.unary .shared (.unary .deref (.reg 15))) -- _14
    | 14 => some (.unary .slice (.reg 14)) -- _13
    | _ => none
  | 9 => fun
    | 6 => some (.named "pcs::whir::WHIR_POW_DOMAIN_TAG") -- _24
    | 7 => some (.unary .shared (.unary .deref (.reg 24))) -- _23
    | 8 => some (.unary .slice (.reg 23)) -- _22
    | _ => none
  | 20 => fun
    | 7 => some (.bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]) -- _55
    | 9 => some (.unary .shared (.reg 55)) -- _56
    | 10 => some (.reg 56) -- _49
    | 11 => some (.unary .shared (.unary .deref (.reg 49))) -- _48
    | 12 => some (.unary .slice (.reg 48)) -- _47
    | 15 => some (.unary .shared (.reg 3)) -- _51
    | 16 => some (.unary .shared (.unary .deref (.reg 51))) -- _50
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2, 3],writes,arguments,observations⟩
def proposed : File
  | 2 => .arg 1
  | 3 => .arg 2
  | 5 => .arg 1
  | 6 => .unequal (.arg 2) (.size 0)
  | 7 => .arg 2
  | 13 => .bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]
  | 14 => .bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]
  | 15 => .bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]
  | 22 => .named "pcs::whir::WHIR_POW_DOMAIN_TAG"
  | 23 => .named "pcs::whir::WHIR_POW_DOMAIN_TAG"
  | 24 => .named "pcs::whir::WHIR_POW_DOMAIN_TAG"
  | 47 => .bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]
  | 48 => .bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]
  | 49 => .bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]
  | 50 => .arg 2
  | 51 => .arg 2
  | 53 => .bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]
  | 54 => .bytes [87,72,73,82,32,80,111,87,32,115,101,101,100,32,118,49]
  | 55 => .bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]
  | 56 => .bytes [87,72,73,82,32,80,111,87,32,110,111,110,99,101,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end proofOfWork

namespace indices
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.flag false) -- _4
    | _ => none
  | 8 => fun
    | 7 => some (.bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]) -- _82
    | 9 => some (.unary .shared (.reg 82)) -- _83
    | 10 => some (.reg 83) -- _16
    | 11 => some (.unary .shared (.unary .deref (.reg 16))) -- _15
    | 12 => some (.unary .slice (.reg 15)) -- _14
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 4 => .flag false
  | 14 => .bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]
  | 15 => .bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]
  | 16 => .bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]
  | 82 => .bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]
  | 83 => .bytes [87,72,73,82,32,99,111,115,101,116,32,113,117,101,114,105,101,115,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end indices

namespace extensionPath
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.unary .discriminant (.unary .deref (.reg 7))) -- _11
    | _ => none
  | 26 => fun
    | 5 => some (.unary .shared (.unary .deref (.reg 1))) -- _37
    | 7 => some (.reg 2) -- _38
    | _ => none
  | 28 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _52
    | 4 => some (.reg 4) -- _53
    | 6 => some (.unary .shared (.unary .deref (.reg 6))) -- _54
    | _ => none
  | 31 => fun
    | 5 => some (.ret 1) -- _51
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4, 6, 7],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 6 => .arg 5
  | 7 => .arg 6
  | 11 => .arg 6
  | 37 => .arg 0
  | 38 => .arg 1
  | 51 => .ret 1
  | 52 => .arg 2
  | 53 => .arg 3
  | 54 => .arg 5
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end extensionPath

namespace tablePaths
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 6 => some (.field 2 (.unary .deref (.reg 1))) -- _14
    | 7 => some (.unary .shared (.unary .deref (.reg 14))) -- _8
    | 8 => some (.unary .length (.reg 8)) -- _7
    | _ => none
  | 2 => fun
    | 0 => some (.binary .pair (.size 0) (.reg 7)) -- _6
    | 1 => some (.unary .range (.reg 6)) -- _5
    | _ => none
  | 4 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _10
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _11
    | 6 => some (.unary .shared (.reg 3)) -- _12
    | 8 => some (.unary .shared (.reg 4)) -- _13
    | 9 => some (.binary .prepend (.reg 10) (.binary .prepend (.reg 11) (.binary .pair (.reg 12) (.reg 13)))) -- _9
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 2, 3, 4],writes,arguments,observations⟩
def proposed : File
  | 1 => .arg 0
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .pair (.size 0) (.length (.field 2 (.arg 0)))
  | 6 => .pair (.size 0) (.length (.field 2 (.arg 0)))
  | 7 => .length (.field 2 (.arg 0))
  | 8 => .field 2 (.arg 0)
  | 9 => .prepend (.arg 0) (.prepend (.arg 1) (.pair (.arg 2) (.arg 3)))
  | 10 => .arg 0
  | 11 => .arg 1
  | 12 => .arg 2
  | 13 => .arg 3
  | 14 => .field 2 (.arg 0)
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end tablePaths

namespace liftContext
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 9 => some (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) -- _5
    | _ => none
  | 2 => fun
    | 1 => some (.reg 1) -- _8
    | 3 => some (.bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]) -- _9
    | 5 => some (.unary .shared (.reg 9)) -- _10
    | 6 => some (.binary .prepend (.reg 10) (.binary .prepend (.reg 5) (.binary .pair (.size 6) (.reg 8)))) -- _4
    | 7 => some (.unary .shared (.reg 4)) -- _3
    | 8 => some (.unary .shared (.unary .deref (.reg 3))) -- _2
    | 10 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 1 => .arg 0
  | 2 => .prepend (.bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]) (.prepend (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) (.pair (.size 6) (.arg 0)))
  | 3 => .prepend (.bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]) (.prepend (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) (.pair (.size 6) (.arg 0)))
  | 4 => .prepend (.bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]) (.prepend (.bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]) (.pair (.size 6) (.arg 0)))
  | 5 => .bytes [49,56,52,52,54,55,52,52,48,54,57,52,49,52,53,56,52,51,50,49]
  | 8 => .arg 0
  | 9 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]
  | 10 => .bytes [72,97,115,116,101,66,111,111,116,115,32,76,105,102,116,87,72,73,82,32,112,97,114,97,109,115,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end liftContext

namespace extensionCoin
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 4 => some (.reg 2) -- _4
    | 6 => some (.ret 1) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[2],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 1
  | 2 => .arg 1
  | 4 => .arg 1
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end extensionCoin


end FormalProof4FHE.HasteBoots.HayateRustSource
