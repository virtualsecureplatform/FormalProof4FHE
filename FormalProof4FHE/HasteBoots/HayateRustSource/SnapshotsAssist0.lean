module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist0
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace profileHash
def seen : Nat → Nat
  | 16 => 0x2
  | 17 => 0x4
  | 18 => 0x8
  | 19 => 0x2
  | 21 => 0x4
  | 22 => 0x8
  | 23 => 0x12
  | 25 => 0x24
  | 26 => 0xfe
  | 27 => 0x52
  | 28 => 0xa4
  | 29 => 0xfe
  | 30 => 0xfe
  | 31 => 0xa4
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end profileHash

namespace trustedParent
def seen : Nat → Nat
  | 15 => 0x2
  | 19 => 0x6
  | 21 => 0x8
  | 24 => 0xfbe
  | 26 => 0x18
  | 28 => 0x20
  | 32 => 0xffe
  | 33 => 0xfb8
  | 35 => 0xa0
  | 37 => 0x100
  | 39 => 0x200
  | 41 => 0xfa0
  | 43 => 0x500
  | 45 => 0xa00
  | 46 => 0xf00
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end trustedParent

namespace helper2
def seen : Nat → Nat
  | 10 => 0x8
  | 21 => 0x8
  | 95 => 0x8
  | 140 => 0x8
  | 143 => 0x8
  | 146 => 0x8
  | 147 => 0x8
  | 150 => 0x8
  | 152 => 0x8
  | 157 => 0x8
  | 158 => 0x8
  | 161 => 0x8
  | 163 => 0x8
  | 164 => 0x8
  | 166 => 0x8
  | 168 => 0x8
  | 171 => 0x8
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper2

namespace helper3
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 12 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 20 => 0x2
  | 22 => 0x2
  | 24 => 0x2
  | 25 => 0x2
  | 27 => 0x2
  | 29 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 32 => 0x2
  | 33 => 0x2
  | 34 => 0x2
  | 35 => 0x2
  | 36 => 0x2
  | 38 => 0x2
  | 39 => 0x2
  | 40 => 0x2
  | 41 => 0x2
  | 42 => 0x2
  | 43 => 0x2
  | 44 => 0x2
  | 45 => 0x2
  | 46 => 0x2
  | 47 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper3

namespace parentContexts
def seen : Nat → Nat
  | 11 => 0x2
  | 13 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end parentContexts

namespace mainOracles
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 11 => 0x2
  | 12 => 0x2
  | 13 => 0x2
  | 14 => 0x2
  | 15 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 18 => 0x2
  | 20 => 0x2
  | 22 => 0x2
  | 24 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end mainOracles

namespace taus
def seen : Nat → Nat
  | 18 => 0x2
  | 19 => 0x4
  | 20 => 0x6
  | 21 => 0x6
  | 22 => 0x6
  | 23 => 0x6
  | 25 => 0x6
  | 26 => 0x6
  | 28 => 0x6
  | 29 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end taus

namespace rotationLoop
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end rotationLoop

namespace matrixContext
def seen : Nat → Nat
  | 3 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end matrixContext

namespace helper9
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0xe
  | 9 => 0x2
  | 11 => 0x2
  | 13 => 0x6
  | 14 => 0x2
  | 15 => 0x6
  | 16 => 0x6
  | 17 => 0x6
  | 18 => 0x6
  | 20 => 0x6
  | 21 => 0x6
  | 22 => 0x6
  | 24 => 0xe
  | 25 => 0xe
  | 26 => 0xe
  | 27 => 0xe
  | 28 => 0xe
  | 30 => 0xe
  | 31 => 0xe
  | 32 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper9

namespace paramContexts
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end paramContexts

namespace virtualBind
def seen : Nat → Nat
  | 8 => 0xe
  | 57 => 0xe
  | 78 => 0xe
  | 131 => 0x2
  | 132 => 0x2
  | 133 => 0x2
  | 134 => 0x2
  | 135 => 0x2
  | 136 => 0x2
  | 138 => 0x2
  | 140 => 0x2
  | 141 => 0x2
  | 144 => 0x6
  | 145 => 0xe
  | 148 => 0x6
  | 149 => 0x6
  | 150 => 0x6
  | 151 => 0x6
  | 153 => 0xe
  | 154 => 0x6
  | 157 => 0xe
  | 158 => 0x6
  | 159 => 0xe
  | 160 => 0xe
  | 161 => 0xe
  | 162 => 0xe
  | 163 => 0xe
  | 165 => 0x1e
  | 167 => 0xe
  | 170 => 0x1e
  | 172 => 0xe
  | 173 => 0x1e
  | 174 => 0xe
  | 175 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end virtualBind

namespace accBind
def seen : Nat → Nat
  | 27 => 0x6
  | 36 => 0x6
  | 72 => 0x6
  | 78 => 0x2
  | 79 => 0x2
  | 80 => 0x2
  | 81 => 0x2
  | 82 => 0x2
  | 84 => 0x2
  | 85 => 0x2
  | 86 => 0x2
  | 87 => 0x6
  | 88 => 0x6
  | 89 => 0x6
  | 90 => 0x6
  | 91 => 0x6
  | 92 => 0x6
  | 93 => 0x6
  | 95 => 0x6
  | 96 => 0x6
  | 97 => 0x6
  | 98 => 0x6
  | 99 => 0x6
  | 101 => 0xe
  | 103 => 0xe
  | 105 => 0xe
  | 107 => 0x1e
  | 108 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end accBind

namespace helper13
def seen : Nat → Nat
  | 23 => 0x1e
  | 32 => 0x1e
  | 67 => 0x1e
  | 70 => 0x2
  | 71 => 0x2
  | 72 => 0x2
  | 73 => 0x2
  | 74 => 0x2
  | 75 => 0x2
  | 77 => 0x2
  | 79 => 0x6
  | 80 => 0x2
  | 81 => 0x6
  | 82 => 0x1e
  | 83 => 0x6
  | 84 => 0x6
  | 85 => 0x6
  | 86 => 0x6
  | 88 => 0x6
  | 90 => 0xe
  | 91 => 0x6
  | 93 => 0xe
  | 94 => 0x1e
  | 96 => 0xe
  | 97 => 0xe
  | 98 => 0xe
  | 99 => 0xe
  | 101 => 0xe
  | 103 => 0x1e
  | 104 => 0xe
  | 106 => 0x1e
  | 107 => 0x1e
  | 109 => 0x1e
  | 110 => 0x1e
  | 111 => 0x1e
  | 113 => 0x3e
  | 115 => 0x1e
  | 117 => 0x3e
  | 118 => 0x1e
  | 119 => 0x3e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper13

namespace rotationStep
def seen : Nat → Nat
  | 5 => 0x8
  | 7 => 0x18
  | 9 => 0x18
  | 10 => 0x18
  | 11 => 0x18
  | 12 => 0x1e
  | 13 => 0x18
  | 15 => 0x18
  | 17 => 0x18
  | 18 => 0x18
  | 21 => 0x18
  | 22 => 0x1e
  | 24 => 0x18
  | 26 => 0x18
  | 28 => 0x18
  | 29 => 0x18
  | 30 => 0x18
  | 31 => 0x18
  | 32 => 0x18
  | 33 => 0x18
  | 34 => 0x18
  | 35 => 0x1a
  | 36 => 0x1a
  | 37 => 0x1a
  | 38 => 0x1a
  | 39 => 0x1a
  | 40 => 0x1a
  | 42 => 0x1a
  | 44 => 0x1a
  | 45 => 0x1a
  | 47 => 0x1a
  | 48 => 0x1e
  | 50 => 0x1a
  | 51 => 0x1e
  | 52 => 0x1a
  | 53 => 0x1e
  | 55 => 0x1a
  | 56 => 0x1e
  | 58 => 0x1a
  | 59 => 0x1a
  | 60 => 0x1a
  | 62 => 0x1a
  | 64 => 0x1a
  | 65 => 0x1a
  | 66 => 0x1e
  | 67 => 0x1e
  | 68 => 0x1e
  | 69 => 0x1e
  | 70 => 0x1e
  | 71 => 0x1e
  | 73 => 0x1e
  | 74 => 0x1e
  | 75 => 0x1e
  | 76 => 0x1e
  | 77 => 0x1e
  | 78 => 0x1e
  | 79 => 0x1e
  | 80 => 0x1e
  | 81 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end rotationStep

namespace matrixPoint
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end matrixPoint


end FormalProof4FHE.HasteBoots.HayateRustSource
