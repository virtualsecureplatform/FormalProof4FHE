module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist3
public import FormalProof4FHE.HasteBoots.HayateRustSnapshots

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace knownStep
def seen : Nat → Nat
  | 5 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end knownStep

namespace extractStep
def seen : Nat → Nat
  | 5 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0xe
  | 12 => 0x2
  | 14 => 0x2
  | 16 => 0x2
  | 17 => 0x2
  | 20 => 0x2
  | 21 => 0xe
  | 25 => 0x2
  | 27 => 0x2
  | 28 => 0x2
  | 29 => 0x2
  | 30 => 0x2
  | 31 => 0x2
  | 32 => 0xa
  | 33 => 0xa
  | 34 => 0xa
  | 35 => 0xa
  | 36 => 0xa
  | 38 => 0xa
  | 40 => 0xa
  | 41 => 0xa
  | 43 => 0xe
  | 44 => 0xe
  | 45 => 0xe
  | 46 => 0xe
  | 47 => 0xe
  | 48 => 0xe
  | 49 => 0xe
  | 51 => 0xe
  | 52 => 0xe
  | 53 => 0xe
  | 54 => 0xe
  | 56 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end extractStep

namespace directIssue
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end directIssue

namespace lookupChild
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x6
  | 6 => 0x6
  | 7 => 0x6
  | 9 => 0xe
  | 11 => 0x16
  | 13 => 0xe
  | 15 => 0x36
  | 17 => 0x36
  | 19 => 0x76
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end lookupChild

namespace repeatProducts
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end repeatProducts

namespace productLayer
def seen : Nat → Nat
  | 9 => 0x6
  | 19 => 0x2
  | 21 => 0x2
  | 22 => 0x2
  | 24 => 0x2
  | 25 => 0x2
  | 28 => 0x2
  | 29 => 0x2
  | 30 => 0x2
  | 31 => 0x6
  | 32 => 0x6
  | 33 => 0x6
  | 34 => 0x6
  | 35 => 0x6
  | 36 => 0x6
  | 38 => 0x6
  | 40 => 0x6
  | 41 => 0x6
  | 43 => 0x6
  | 44 => 0x6
  | 45 => 0x6
  | 46 => 0x6
  | 47 => 0x6
  | 48 => 0x6
  | 49 => 0x6
  | 50 => 0x6
  | 51 => 0x6
  | 52 => 0x6
  | 53 => 0x6
  | 54 => 0x6
  | 55 => 0x6
  | 56 => 0x6
  | 57 => 0x6
  | 58 => 0x6
  | 59 => 0xe
  | 60 => 0x1e
  | 61 => 0x1e
  | 62 => 0x1e
  | 64 => 0x1e
  | 66 => 0x1e
  | 67 => 0x1e
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end productLayer

namespace helper54
def seen : Nat → Nat
  | 13 => 0x2
  | 15 => 0x4
  | 19 => 0xa
  | 21 => 0x14
  | 26 => 0x1e
  | 31 => 0x20
  | 33 => 0x40
  | 34 => 0x60
  | 36 => 0x60
  | 38 => 0x60
  | 40 => 0x60
  | 42 => 0x60
  | 43 => 0x60
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper54

namespace helper55
def seen : Nat → Nat
  | 9 => 0x2
  | 11 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper55

namespace variablePoint
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end variablePoint

namespace stageWeights
def seen : Nat → Nat
  | 36 => 0x2
  | 38 => 0x2
  | 40 => 0x2
  | 41 => 0x2
  | 42 => 0x6
  | 44 => 0x2
  | 46 => 0x2
  | 50 => 0x2
  | 51 => 0x2
  | 55 => 0x2
  | 56 => 0x6
  | 59 => 0x2
  | 60 => 0x6
  | 63 => 0x6
  | 64 => 0x6
  | 67 => 0x6
  | 68 => 0x6
  | 73 => 0x6
  | 74 => 0x6
  | 75 => 0x6
  | 79 => 0x6
  | 82 => 0x6
  | 83 => 0x6
  | 86 => 0x6
  | 87 => 0x6
  | 88 => 0x6
  | 91 => 0x6
  | 92 => 0x6
  | 94 => 0x6
  | 95 => 0x6
  | 96 => 0x6
  | 97 => 0x6
  | 98 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end stageWeights

namespace helper58
def seen : Nat → Nat
  | 15 => 0x2
  | 16 => 0x6
  | 17 => 0x6
  | 18 => 0xe
  | 20 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper58

namespace helper59
def seen : Nat → Nat
  | 3 => 0x2
  | 4 => 0x2
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end helper59

namespace stackedIssue
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end stackedIssue

namespace directBind
def seen : Nat → Nat
  | 20 => 0x6
  | 37 => 0x6
  | 46 => 0x6
  | 59 => 0x6
  | 93 => 0x2
  | 94 => 0x2
  | 95 => 0x2
  | 96 => 0x2
  | 97 => 0x2
  | 98 => 0x2
  | 100 => 0x2
  | 102 => 0x6
  | 103 => 0x2
  | 105 => 0x6
  | 106 => 0x6
  | 108 => 0x6
  | 109 => 0x6
  | 110 => 0x6
  | 112 => 0xe
  | 114 => 0x6
  | 116 => 0xe
  | 117 => 0x6
  | 118 => 0xe
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end directBind

namespace tupleDraw
def seen : Nat → Nat
  | 3 => 0x2
  | 5 => 0x2
  | 7 => 0x2
  | 10 => 0x2
  | 12 => 0x6
  | 14 => 0x6
  | 15 => 0x6
  | 16 => 0x6
  | 17 => 0x6
  | 18 => 0x6
  | 19 => 0x6
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end tupleDraw

namespace productCubics
def seen : Nat → Nat
  | _ => 0

theorem fresh :
    HayateRustSnapshots.valid registers blocks seen = true :=
  by decide +kernel

end productCubics


end FormalProof4FHE.HasteBoots.HayateRustSource
