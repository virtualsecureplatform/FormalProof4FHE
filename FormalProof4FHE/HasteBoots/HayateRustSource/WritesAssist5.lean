module
public import FormalProof4FHE.HasteBoots.HayateRustSource.LocalsAssist5
public import FormalProof4FHE.HasteBoots.HayateRustProvenance

@[expose] public section
-- Generated from local writes by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustLocals

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace drawRows
def writes : Nat → Nat → Option Term
  | 4 => fun
    | 10 => some (.bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]) -- _16
    | 12 => some (.unary .shared (.reg 16)) -- _17
    | 13 => some (.reg 17) -- _15
    | 14 => some (.unary .shared (.unary .deref (.reg 15))) -- _14
    | 15 => some (.unary .slice (.reg 14)) -- _13
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[],writes,arguments,observations⟩
def proposed : File
  | 13 => .bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]
  | 14 => .bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]
  | 15 => .bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]
  | 16 => .bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]
  | 17 => .bytes [76,105,102,116,87,72,73,82,32,109,117,108,116,105,45,114,111,111,116,32,114,111,119,32,102,111,108,100,32,114]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end drawRows

namespace helper81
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

end helper81

namespace multiPath
def writes : Nat → Nat → Option Term
  | 2 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 3))) -- _9
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[3],writes,arguments,observations⟩
def proposed : File
  | 3 => .arg 2
  | 9 => .arg 2
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end multiPath

namespace helper83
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

end helper83

namespace stackedBind
def writes : Nat → Nat → Option Term
  | 6 => fun
    | 2 => some (.size 0) -- _14
    | _ => none
  | 10 => fun
    | 0 => some (.field 0 (.binary .idx (.unary .deref (.reg 4)) (.reg 14))) -- _13
    | 3 => some (.unary .shared (.unary .deref (.reg 13))) -- _18
    | 4 => some (.field 2 (.reg 18)) -- _17
    | _ => none
  | 22 => fun
    | 6 => some (.unary .shared (.unary .deref (.reg 13))) -- _32
    | 7 => some (.field 1 (.reg 32)) -- _31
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
  | 0 => .pair (.add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))) (.field 2 (.field 0 (.idx (.arg 3) (.size 0))))
  | 2 => .arg 1
  | 3 => .arg 2
  | 4 => .arg 3
  | 13 => .field 0 (.idx (.arg 3) (.size 0))
  | 14 => .size 0
  | 17 => .field 2 (.field 0 (.idx (.arg 3) (.size 0)))
  | 18 => .field 0 (.idx (.arg 3) (.size 0))
  | 27 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 28 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 29 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 30 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 31 => .field 1 (.field 0 (.idx (.arg 3) (.size 0)))
  | 32 => .field 0 (.idx (.arg 3) (.size 0))
  | 33 => .logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0))))
  | 34 => .logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0))))
  | 35 => .field 2 (.field 0 (.idx (.arg 3) (.size 0)))
  | 40 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 60 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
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
  | 114 => .pair (.add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))) (.field 2 (.field 0 (.idx (.arg 3) (.size 0))))
  | 115 => .add (.field 1 (.field 0 (.idx (.arg 3) (.size 0)))) (.logTwo (.field 2 (.field 0 (.idx (.arg 3) (.size 0)))))
  | 116 => .field 2 (.field 0 (.idx (.arg 3) (.size 0)))
  | 135 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | 136 => .bytes [112,97,99,107,101,100,32,99,97,110,111,110,105,99,97,108,32,98,97,99,107,101,110,100,32,101,120,116,101,110,115,105,111,110,32,116,117,112,108,101,32,108,111,111,107,117,112,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end stackedBind

namespace helper85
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

end helper85

namespace helper86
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

end helper86

namespace plainDigest
def writes : Nat → Nat → Option Term
  | 18 => fun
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

end plainDigest

namespace helper88
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 44 => some (.unary .shared (.unary .deref (.reg 3))) -- _10
    | 45 => some (.unary .length (.reg 10)) -- _9
    | _ => none
  | 2 => fun
    | 2 => some (.reg 9) -- _12
    | _ => none
  | 12 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _19
    | 4 => some (.ret 1) -- _18
    | _ => none
  | 14 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _21
    | 3 => some (.unary .roundCount (.reg 21)) -- _20
    | _ => none
  | 55 => fun
    | 5 => some (.unary .shared (.reg 18)) -- _81
    | 6 => some (.unary .shared (.unary .deref (.reg 81))) -- _80
    | 8 => some (.unary .shared (.unary .deref (.reg 3))) -- _82
    | 13 => some (.unary .shared (.field 0 (.unary .deref (.reg 5)))) -- _86
    | 14 => some (.unary .shared (.unary .deref (.reg 86))) -- _85
    | 15 => some (.unary .deref (.reg 85)) -- _84
    | _ => none
  | 57 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 84))) -- _83
    | 5 => some (.unary .shared (.field 1 (.unary .deref (.reg 5)))) -- _90
    | 6 => some (.unary .shared (.unary .deref (.reg 90))) -- _89
    | 7 => some (.unary .deref (.reg 89)) -- _88
    | _ => none
  | 58 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 88))) -- _87
    | 5 => some (.unary .shared (.field 2 (.unary .deref (.reg 5)))) -- _94
    | 6 => some (.unary .shared (.unary .deref (.reg 94))) -- _93
    | 7 => some (.unary .deref (.reg 93)) -- _92
    | _ => none
  | 59 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 92))) -- _91
    | _ => none
  | 64 => fun
    | 7 => some (.bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]) -- _551
    | 9 => some (.unary .shared (.reg 551)) -- _552
    | 10 => some (.reg 552) -- _104
    | 11 => some (.unary .shared (.unary .deref (.reg 104))) -- _103
    | 12 => some (.unary .slice (.reg 103)) -- _102
    | _ => none
  | 68 => fun
    | 2 => some (.reg 6) -- _115
    | _ => none
  | 72 => fun
    | 2 => some (.unary .shared (.field 3 (.unary .deref (.reg 5)))) -- _138
    | _ => none
  | 81 => fun
    | 7 => some (.bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]) -- _553
    | 9 => some (.unary .shared (.reg 553)) -- _554
    | 10 => some (.reg 554) -- _144
    | 11 => some (.unary .shared (.unary .deref (.reg 144))) -- _143
    | 12 => some (.unary .slice (.reg 143)) -- _142
    | 14 => some (.ret 4) -- _140
    | _ => none
  | 82 => fun
    | 10 => some (.bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]) -- _555
    | 12 => some (.unary .shared (.reg 555)) -- _556
    | 13 => some (.reg 556) -- _130
    | 14 => some (.unary .shared (.unary .deref (.reg 130))) -- _129
    | 15 => some (.unary .slice (.reg 129)) -- _128
    | _ => none
  | 85 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 4))) -- _149
    | 4 => some (.reg 140) -- _150
    | 7 => some (.unary .shared (.field 3 (.unary .deref (.reg 5)))) -- _152
    | 8 => some (.unary .shared (.unary .deref (.reg 152))) -- _151
    | 10 => some (.reg 7) -- _153
    | 12 => some (.ret 15) -- _148
    | _ => none
  | 88 => fun
    | 5 => some (.field 2 (.reg 148)) -- _147
    | 6 => some (.unary .discriminant (.reg 7)) -- _154
    | _ => none
  | 89 => fun
    | 9 => some (.bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]) -- _557
    | 11 => some (.unary .shared (.reg 557)) -- _558
    | 12 => some (.reg 558) -- _160
    | 13 => some (.unary .shared (.unary .deref (.reg 160))) -- _159
    | 14 => some (.unary .slice (.reg 159)) -- _158
    | _ => none
  | 92 => fun
    | 3 => some (.unary .shared (.field 2 (.unary .deref (.reg 1)))) -- _165
    | 4 => some (.binary .index (.reg 165) (.size 0)) -- _164
    | _ => none
  | 94 => fun
    | 0 => some (.unary .deref (.reg 164)) -- _163
    | 10 => some (.unary .shared (.field 4 (.unary .deref (.reg 5)))) -- _173
    | 11 => some (.unary .shared (.unary .deref (.reg 173))) -- _172
    | 12 => some (.unary .deref (.reg 172)) -- _171
    | _ => none
  | 95 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 171))) -- _170
    | 2 => some (.reg 147) -- _174
    | 4 => some (.reg 163) -- _175
    | 5 => some (.ret 7) -- _168
    | _ => none
  | 96 => fun
    | 0 => some (.unary .branch (.reg 168)) -- _167
    | _ => none
  | 98 => fun
    | 1 => some (.unary .payload (.reg 167)) -- _179
    | 3 => some (.reg 179) -- _166
    | _ => none
  | 100 => fun
    | 3 => some (.reg 166) -- _181
    | 5 => some (.field 0 (.unary .deref (.reg 1))) -- _182
    | 7 => some (.reg 20) -- _183
    | 9 => some (.ret 16) -- _180
    | _ => none
  | 115 => fun
    | 40 => some (.unary .shared (.field 7 (.unary .deref (.reg 5)))) -- _222
    | 41 => some (.unary .shared (.unary .deref (.reg 222))) -- _221
    | 42 => some (.unary .deref (.reg 221)) -- _220
    | _ => none
  | 116 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 220))) -- _219
    | 5 => some (.unary .shared (.field 2 (.unary .deref (.reg 1)))) -- _226
    | 6 => some (.unary .shared (.unary .deref (.reg 226))) -- _225
    | 7 => some (.unary .deref (.reg 225)) -- _224
    | _ => none
  | 117 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 224))) -- _223
    | 2 => some (.field 8 (.unary .deref (.reg 1))) -- _227
    | 4 => some (.unary .shared (.unary .deref (.reg 1))) -- _228
    | _ => none
  | 118 => fun
    | 9 => some (.reg 180) -- _238
    | 12 => some (.ret 8) -- _218
    | _ => none
  | 119 => fun
    | 0 => some (.unary .branch (.reg 218)) -- _217
    | _ => none
  | 121 => fun
    | 1 => some (.unary .payload (.reg 217)) -- _243
    | 2 => some (.reg 243) -- _216
    | _ => none
  | 123 => fun
    | 7 => some (.bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]) -- _559
    | 9 => some (.unary .shared (.reg 559)) -- _560
    | 10 => some (.reg 560) -- _248
    | 11 => some (.unary .shared (.unary .deref (.reg 248))) -- _247
    | 12 => some (.unary .slice (.reg 247)) -- _246
    | 15 => some (.unary .shared (.field 8 (.unary .deref (.reg 5)))) -- _250
    | 16 => some (.unary .shared (.unary .deref (.reg 250))) -- _249
    | _ => none
  | 127 => fun
    | 5 => some (.field 7 (.unary .deref (.reg 1))) -- _254
    | 7 => some (.field 10 (.unary .deref (.reg 5))) -- _255
    | _ => none
  | 147 => fun
    | 2 => some (.reg 20) -- _298
    | _ => none
  | 149 => fun
    | 2 => some (.unary .shared (.field 9 (.unary .deref (.reg 5)))) -- _300
    | _ => none
  | 150 => fun
    | 5 => some (.unary .shared (.reg 18)) -- _447
    | 6 => some (.unary .shared (.unary .deref (.reg 447))) -- _446
    | _ => none
  | 156 => fun
    | 3 => some (.unary .shared (.field 9 (.unary .deref (.reg 5)))) -- _462
    | 4 => some (.unary .shared (.unary .deref (.reg 462))) -- _461
    | 15 => some (.ret 12) -- _445
    | _ => none
  | 159 => fun
    | 0 => some (.unary .branch (.reg 445)) -- _444
    | _ => none
  | 165 => fun
    | 1 => some (.unary .payload (.reg 444)) -- _471
    | 2 => some (.reg 471) -- _443
    | 8 => some (.unary .shared (.field 0 (.unary .deref (.reg 443)))) -- _476
    | 9 => some (.unary .shared (.unary .deref (.reg 476))) -- _475
    | 10 => some (.unary .deref (.reg 475)) -- _474
    | _ => none
  | 170 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 474))) -- _473
    | _ => none
  | 174 => fun
    | 11 => some (.unary .shared (.field 1 (.reg 216))) -- _487
    | 12 => some (.unary .shared (.unary .deref (.reg 487))) -- _486
    | 13 => some (.unary .deref (.reg 486)) -- _485
    | _ => none
  | 177 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 485))) -- _484
    | 5 => some (.unary .shared (.field 8 (.unary .deref (.reg 5)))) -- _491
    | 6 => some (.unary .shared (.unary .deref (.reg 491))) -- _490
    | 7 => some (.unary .deref (.reg 490)) -- _489
    | _ => none
  | 179 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 489))) -- _488
    | 2 => some (.field 5 (.unary .deref (.reg 1))) -- _492
    | 3 => some (.ret 17) -- _472
    | _ => none
  | 216 => fun
    | 3 => some (.unary .shared (.reg 216)) -- _515
    | 4 => some (.unary .shared (.unary .deref (.reg 515))) -- _514
    | 9 => some (.unary .shared (.field 8 (.unary .deref (.reg 5)))) -- _519
    | 10 => some (.unary .shared (.unary .deref (.reg 519))) -- _518
    | 11 => some (.unary .deref (.reg 518)) -- _517
    | _ => none
  | 219 => fun
    | 0 => some (.unary .shared (.unary .deref (.reg 517))) -- _516
    | 2 => some (.field 5 (.unary .deref (.reg 1))) -- _520
    | _ => none
  | 222 => fun
    | 1 => some (.ret 18) -- _513
    | _ => none
  | 229 => fun
    | 1 => some (.reg 140) -- _526
    | 2 => some (.unary .ok (.reg 526)) -- _0
    | _ => none
  | _ => fun _ => none

def registers : HayateRustAssignments.Program :=
  ⟨[1, 3, 4, 5, 6, 7],writes,arguments,observations⟩
def proposed : File
  | 0 => .ret 4
  | 1 => .arg 0
  | 3 => .arg 2
  | 4 => .arg 3
  | 5 => .arg 4
  | 6 => .arg 5
  | 7 => .arg 6
  | 9 => .length (.arg 2)
  | 10 => .arg 2
  | 12 => .length (.arg 2)
  | 18 => .ret 1
  | 19 => .arg 0
  | 20 => .length (.field 2 (.arg 0))
  | 21 => .arg 0
  | 80 => .ret 1
  | 81 => .ret 1
  | 82 => .arg 2
  | 83 => .field 0 (.arg 4)
  | 84 => .field 0 (.arg 4)
  | 85 => .field 0 (.arg 4)
  | 86 => .field 0 (.arg 4)
  | 87 => .field 1 (.arg 4)
  | 88 => .field 1 (.arg 4)
  | 89 => .field 1 (.arg 4)
  | 90 => .field 1 (.arg 4)
  | 91 => .field 2 (.arg 4)
  | 92 => .field 2 (.arg 4)
  | 93 => .field 2 (.arg 4)
  | 94 => .field 2 (.arg 4)
  | 102 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]
  | 103 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]
  | 104 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]
  | 115 => .arg 5
  | 128 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]
  | 129 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]
  | 130 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]
  | 138 => .field 3 (.arg 4)
  | 140 => .ret 4
  | 142 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]
  | 143 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]
  | 144 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]
  | 147 => .field 2 (.ret 15)
  | 148 => .ret 15
  | 149 => .arg 3
  | 150 => .ret 4
  | 151 => .field 3 (.arg 4)
  | 152 => .field 3 (.arg 4)
  | 153 => .arg 6
  | 154 => .arg 6
  | 158 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]
  | 159 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]
  | 160 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]
  | 163 => .field 0 (.field 2 (.arg 0))
  | 164 => .field 0 (.field 2 (.arg 0))
  | 165 => .field 2 (.arg 0)
  | 166 => .ret 7
  | 167 => .ret 7
  | 168 => .ret 7
  | 170 => .field 4 (.arg 4)
  | 171 => .field 4 (.arg 4)
  | 172 => .field 4 (.arg 4)
  | 173 => .field 4 (.arg 4)
  | 174 => .field 2 (.ret 15)
  | 175 => .field 0 (.field 2 (.arg 0))
  | 179 => .ret 7
  | 180 => .ret 16
  | 181 => .ret 7
  | 182 => .field 0 (.arg 0)
  | 183 => .length (.field 2 (.arg 0))
  | 216 => .ret 8
  | 217 => .ret 8
  | 218 => .ret 8
  | 219 => .field 7 (.arg 4)
  | 220 => .field 7 (.arg 4)
  | 221 => .field 7 (.arg 4)
  | 222 => .field 7 (.arg 4)
  | 223 => .field 2 (.arg 0)
  | 224 => .field 2 (.arg 0)
  | 225 => .field 2 (.arg 0)
  | 226 => .field 2 (.arg 0)
  | 227 => .field 8 (.arg 0)
  | 228 => .arg 0
  | 238 => .ret 16
  | 243 => .ret 8
  | 246 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 247 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 248 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 249 => .field 8 (.arg 4)
  | 250 => .field 8 (.arg 4)
  | 254 => .field 7 (.arg 0)
  | 255 => .field 10 (.arg 4)
  | 298 => .length (.field 2 (.arg 0))
  | 300 => .field 9 (.arg 4)
  | 443 => .ret 12
  | 444 => .ret 12
  | 445 => .ret 12
  | 446 => .ret 1
  | 447 => .ret 1
  | 461 => .field 9 (.arg 4)
  | 462 => .field 9 (.arg 4)
  | 471 => .ret 12
  | 472 => .ret 17
  | 473 => .field 0 (.ret 12)
  | 474 => .field 0 (.ret 12)
  | 475 => .field 0 (.ret 12)
  | 476 => .field 0 (.ret 12)
  | 484 => .field 1 (.ret 8)
  | 485 => .field 1 (.ret 8)
  | 486 => .field 1 (.ret 8)
  | 487 => .field 1 (.ret 8)
  | 488 => .field 8 (.arg 4)
  | 489 => .field 8 (.arg 4)
  | 490 => .field 8 (.arg 4)
  | 491 => .field 8 (.arg 4)
  | 492 => .field 5 (.arg 0)
  | 513 => .ret 18
  | 514 => .ret 8
  | 515 => .ret 8
  | 516 => .field 8 (.arg 4)
  | 517 => .field 8 (.arg 4)
  | 518 => .field 8 (.arg 4)
  | 519 => .field 8 (.arg 4)
  | 520 => .field 5 (.arg 0)
  | 526 => .ret 4
  | 551 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]
  | 552 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,105,110,115,116,97,110,99,101,32,118,50]
  | 553 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]
  | 554 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,109,117,108,116,105,45,114,111,111,116,32,101,116,97,32,118,49]
  | 555 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]
  | 556 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,109,97,115,107,32,118,49]
  | 557 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]
  | 558 => .bytes [87,72,73,82,32,115,104,97,114,101,100,32,90,75,32,98,108,105,110,100,101,100,32,115,105,103,109,97,95,111,116,112,32,118,49]
  | 559 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | 560 => .bytes [87,72,73,82,32,102,105,110,97,108,32,112,111,108,121,32,118,49]
  | _ => .hole
def partition : HayateRustProvenance.Partition :=
  ⟨proposed,.plain,0,0,0⟩

theorem checked_writes : HayateRustProvenance.valid registers equations blocks partition = true :=
  by decide +kernel

end helper88

namespace helper89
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

end helper89

namespace helper90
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

end helper90

namespace helper91
def writes : Nat → Nat → Option Term
  | 0 => fun
    | 2 => some (.unary .shared (.unary .deref (.reg 1))) -- _5
    | 4 => some (.unary .shared (.unary .deref (.reg 2))) -- _6
    | 6 => some (.reg 3) -- _7
    | 8 => some (.reg 4) -- _8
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

end helper91

namespace helper92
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

end helper92

namespace extensionHash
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

end extensionHash

namespace helper94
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

end helper94

namespace liftDigest
def writes : Nat → Nat → Option Term
  | 19 => fun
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

end liftDigest


end FormalProof4FHE.HasteBoots.HayateRustSource
