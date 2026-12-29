module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist3
public import FormalProof4FHE.HasteBoots.HayateRustInitialization

@[expose] public section
-- Generated from register assignments by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace knownStep
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0x94
  | 5 => 0x95
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end knownStep

namespace extractStep
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0xe41fc
  | 5 => 0xfd1fc
  | 7 => 0xfd9fc
  | 8 => 0xfddfc
  | 9 => 0xfddfc
  | 10 => 0xfddfc
  | 11 => 0xfddfc
  | 12 => 0x8fdffc
  | 14 => 0xfddfd
  | 16 => 0xc0000000001c388fdffc
  | 17 => 0xfddfd
  | 20 => 0xc0000000001fb88fdffc
  | 21 => 0xfddfd
  | 25 => 0x1c00000000e1ff88fdffc
  | 27 => 0x1c00000000fdff88fdffc
  | 28 => 0x3c0000000effff88fdffc
  | 29 => 0x3c000000efffff88fdffc
  | 30 => 0x3c000070ffffff88fdffc
  | 31 => 0x3c00007effffff88fdffc
  | 32 => 0x3c00007fffffffc8fdffc
  | 33 => 0x3c00007fffffffe8fdffc
  | 34 => 0x3c00007fffffffe8fdffc
  | 35 => 0x3c00007fffffffe8fdffc
  | 36 => 0x3c00047ffffffff8fdffc
  | 38 => 0x3c00007fffffffe8fdffd
  | 40 => 0x3c0ec47ffffffff8fdffc
  | 41 => 0x3c00007fffffffe8fdffd
  | 43 => 0x3c0fc47ffffffff8fdffc
  | 44 => 0x3c00007fffffffe8fdffd
  | 45 => 0x3c0fc47ffffffff8fdffc
  | 46 => 0x3c0fc47ffffffff8fdffc
  | 47 => 0x3c0fc47ffffffff8fdffc
  | 48 => 0x3c0fc47ffffffff8fdffc
  | 49 => 0x3c0fc47ffffffff8fdffc
  | 51 => 0x3c0fc47ffffffff8fdffd
  | 52 => 0x3d0fc47ffffffff8fdffd
  | 53 => 0x3c0fc47ffffffff8fdffd
  | 54 => 0x3d0fc47ffffffff8fdffd
  | 56 => 0x3d0fc47ffffffff8fdffd
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end extractStep

namespace directIssue
def initialized : Nat → Nat
  | 1 => 0x4
  | 2 => 0x4
  | 4 => 0x4
  | 5 => 0x4
  | 6 => 0x4
  | 8 => 0x4
  | 10 => 0x4
  | 12 => 0x4
  | 14 => 0x4
  | 16 => 0x40000004
  | 19 => 0x40000004
  | 20 => 0x40000004
  | 21 => 0x40000004
  | 22 => 0x40000004
  | 23 => 0x40000004
  | 24 => 0x40000004
  | 26 => 0x40000005
  | 27 => 0x40000004
  | 28 => 0x40000005
  | 29 => 0x40000004
  | 30 => 0x40000004
  | 31 => 0x40000004
  | 32 => 0x40000005
  | 33 => 0x40000004
  | 34 => 0x40000004
  | 35 => 0x40000004
  | 36 => 0x40000004
  | 37 => 0x40000005
  | 38 => 0x40000004
  | 39 => 0x40000004
  | 40 => 0x40000004
  | 41 => 0x40000005
  | 42 => 0x40000004
  | 43 => 0x40000004
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end directIssue

namespace lookupChild
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0x600000003e4
  | 5 => 0x600000007e4
  | 6 => 0x600000007e4
  | 7 => 0x600000007e4
  | 9 => 0x7e00000fc7e4
  | 11 => 0x186000e0007e4
  | 13 => 0x7e00000fc7e4
  | 15 => 0x186000e0007e4
  | 17 => 0x7861c0e0007e4
  | 19 => 0x7861c0e0007e4
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end lookupChild

namespace repeatProducts
def initialized : Nat → Nat
  | 25 => 0x1
  | 27 => 0x1
  | 29 => 0x1
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end repeatProducts

namespace productLayer
def initialized : Nat → Nat
  | 1 => 0x4c
  | 3 => 0x1cc
  | 4 => 0x1cc
  | 5 => 0x1cc
  | 6 => 0x1cc
  | 8 => 0x1cc
  | 9 => 0x1cd
  | 10 => 0x1cc
  | 11 => 0x1cc
  | 13 => 0x1cc
  | 15 => 0x1cc
  | 16 => 0x1cc
  | 17 => 0x1cc
  | 19 => 0x3000000000000000000000000e0001cc
  | 21 => 0x3000000000000000000000000e0001cc
  | 22 => 0x3000000000000000000000020e0001cc
  | 24 => 0x3000000000000000000000020e0001cc
  | 25 => 0x3000000000000000000000020e0001cc
  | 28 => 0x3000000000000000000000020e0001cc
  | 29 => 0x3000000000000000007400020e0001cc
  | 30 => 0x3000000000000000000000020e0001cc
  | 31 => 0x3000000000000000007c00020e0001cc
  | 32 => 0x3000000000000000007c00020e0001cc
  | 33 => 0x3000000000000000007c00020e0001cc
  | 34 => 0x3000000000000000007c00020e0001cc
  | 35 => 0x3000000000000000007c00020e0001cc
  | 36 => 0x3000000000000000007c00020e0001cc
  | 38 => 0x3000000000000000007c00020e0001cd
  | 40 => 0x3000000000000000007c00020e0001cc
  | 41 => 0x3000000000000000007c00020e0001cd
  | 43 => 0x3000000000000000007c00020e0001cc
  | 44 => 0x3000000000000000007c00020e0001cd
  | 45 => 0x3000000000000000007c00020e0001cc
  | 46 => 0x3000000000000000007c00020e0001cd
  | 47 => 0x3000000000000000007c00020e0001cc
  | 48 => 0x3000000000000000007c00020e0001cc
  | 49 => 0x3000000000000000007c00020e0001cc
  | 50 => 0x3000000000001000007c00020e0001cc
  | 51 => 0x3000000000001000007c00020e0001cc
  | 52 => 0x3000000000001000007c00020e0001cc
  | 53 => 0x3000000000001000007c00020e0001cc
  | 54 => 0x3000000000001000007c00020e0001cc
  | 55 => 0x3000000000001000007c00020e0001cc
  | 56 => 0x3000000000001000007c00020e0001cc
  | 57 => 0x3000000000001000007c00020e0001cc
  | 58 => 0x3000000000001000007c00020e0001cd
  | 59 => 0xf0000000e0001000007c00020e0001cc
  | 60 => 0x3f0000700e0001000007c00020e0001cc
  | 61 => 0x3f0000700e0001000007c00020e0001cc
  | 62 => 0x3f0000700e0001000007c00020e0001cc
  | 64 => 0x3f0000700e0001000007c00020e0001cc
  | 66 => 0x3f0000700e0001000007c00020e0001cc
  | 67 => 0x3f0000700e0001000007c00020e0001cc
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end productLayer

namespace helper54
def initialized : Nat → Nat
  | 1 => 0xc
  | 3 => 0xc
  | 4 => 0xc
  | 5 => 0xc
  | 7 => 0xc
  | 8 => 0x8000000000c
  | 9 => 0x8000000000c
  | 11 => 0xc
  | 13 => 0x300000fc8000000000c
  | 15 => 0xc03f00008000000000c
  | 17 => 0xc
  | 19 => 0x330003cfc8000000000c
  | 21 => 0xccf3f00008000000000c
  | 23 => 0xc
  | 26 => 0x8000000000c
  | 28 => 0x8000c
  | 29 => 0x8000c
  | 31 => 0x300000000000000e8000c
  | 33 => 0xc0000000000001c08000c
  | 34 => 0x8000c
  | 36 => 0x8000c
  | 38 => 0x8000c
  | 40 => 0x8000c
  | 42 => 0x8000c
  | 43 => 0x8000c
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper54

namespace helper55
def initialized : Nat → Nat
  | 1 => 0xc
  | 3 => 0xc
  | 4 => 0xc
  | 5 => 0xc
  | 7 => 0xc
  | 9 => 0x601e00c
  | 11 => 0x1ef9e00c
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper55

namespace variablePoint
def initialized : Nat → Nat
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end variablePoint

namespace stageWeights
def initialized : Nat → Nat
  | 1 => 0x2
  | 2 => 0x202
  | 3 => 0x202
  | 4 => 0xa02
  | 5 => 0xa02
  | 6 => 0x1a02
  | 7 => 0x202
  | 9 => 0x1a02
  | 11 => 0x202
  | 12 => 0x1a02
  | 13 => 0x1a02
  | 15 => 0x202
  | 16 => 0x1a02
  | 17 => 0x1a02
  | 18 => 0x202
  | 19 => 0x1a02
  | 20 => 0x1a02
  | 22 => 0x202
  | 24 => 0x1a02
  | 27 => 0x202
  | 28 => 0x202
  | 29 => 0x1a02
  | 30 => 0x1a02
  | 31 => 0x202
  | 33 => 0x1a02
  | 34 => 0x202
  | 36 => 0x1a02
  | 37 => 0x202
  | 38 => 0x1a02
  | 39 => 0x202
  | 40 => 0x1a02
  | 41 => 0x1a02
  | 42 => 0x202
  | 43 => 0x202
  | 44 => 0x1a02
  | 46 => 0x1a03
  | 48 => 0x202
  | 50 => 0x1a02
  | 51 => 0x1a03
  | 53 => 0x202
  | 55 => 0x1a02
  | 56 => 0x1a02
  | 57 => 0x202
  | 59 => 0x1a02
  | 60 => 0x1a02
  | 61 => 0x202
  | 63 => 0x1a02
  | 64 => 0x1a02
  | 65 => 0x202
  | 66 => 0x202
  | 67 => 0x1a02
  | 68 => 0x1a02
  | 70 => 0x202
  | 72 => 0x203
  | 73 => 0x1a02
  | 74 => 0x1a02
  | 75 => 0x1a02
  | 77 => 0x202
  | 78 => 0x203
  | 79 => 0x1a02
  | 82 => 0x1a03
  | 83 => 0x1a02
  | 84 => 0x202
  | 85 => 0x203
  | 86 => 0x1a02
  | 87 => 0x1a03
  | 88 => 0x1a02
  | 89 => 0x202
  | 90 => 0x203
  | 91 => 0x1a02
  | 92 => 0x1a03
  | 93 => 0x202
  | 94 => 0x1a02
  | 95 => 0x1a02
  | 96 => 0x1a02
  | 97 => 0x1a02
  | 98 => 0x1a03
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end stageWeights

namespace helper58
def initialized : Nat → Nat
  | 1 => 0x42
  | 2 => 0x42
  | 3 => 0x42
  | 4 => 0x42
  | 5 => 0x42
  | 6 => 0x42
  | 7 => 0x43
  | 9 => 0x42
  | 12 => 0x42
  | 13 => 0x42
  | 14 => 0x42
  | 15 => 0x180000021c000000042
  | 16 => 0x180000021c000000042
  | 17 => 0x180000821c000000042
  | 18 => 0x183000821c000000042
  | 19 => 0x43
  | 20 => 0x183000821c000000042
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper58

namespace helper59
def initialized : Nat → Nat
  | 1 => 0x7a
  | 3 => 0x5d7a
  | 4 => 0x5d7a
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper59

namespace stackedIssue
def initialized : Nat → Nat
  | 1 => 0x4
  | 2 => 0x4
  | 4 => 0x4
  | 5 => 0x4
  | 6 => 0x4
  | 8 => 0x4
  | 10 => 0x4
  | 12 => 0x4
  | 14 => 0x4
  | 16 => 0x40000004
  | 19 => 0x40000004
  | 20 => 0x40000004
  | 21 => 0x40000004
  | 22 => 0x40000004
  | 23 => 0x40000004
  | 24 => 0x40000004
  | 26 => 0x40000005
  | 27 => 0x40000004
  | 28 => 0x40000005
  | 29 => 0x40000004
  | 30 => 0x40000004
  | 31 => 0x40000004
  | 32 => 0x40000005
  | 33 => 0x40000004
  | 34 => 0x40000004
  | 35 => 0x40000004
  | 36 => 0x40000004
  | 37 => 0x40000005
  | 38 => 0x40000004
  | 39 => 0x40000004
  | 40 => 0x40000004
  | 41 => 0x40000005
  | 42 => 0x40000004
  | 43 => 0x40000004
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end stackedIssue

namespace directBind
def initialized : Nat → Nat
  | 1 => 0x1c
  | 3 => 0x1c
  | 5 => 0x1c
  | 6 => 0x1c
  | 7 => 0x1c
  | 9 => 0x1c
  | 11 => 0x401c
  | 13 => 0x6601c
  | 14 => 0x6601c
  | 15 => 0x6601c
  | 17 => 0x6601c
  | 18 => 0x6601c
  | 19 => 0x6601c
  | 20 => 0x6601d
  | 22 => 0x6601c
  | 23 => 0x6601c
  | 24 => 0x6601c
  | 26 => 0x18006601c
  | 28 => 0xd8006601c
  | 30 => 0xfc006601c
  | 32 => 0xfe006601c
  | 34 => 0xff006601c
  | 35 => 0xff006601c
  | 36 => 0xff006601c
  | 37 => 0xff006601c
  | 38 => 0x10ff806601c
  | 40 => 0xff006601d
  | 42 => 0x10ff806601c
  | 43 => 0xff006601d
  | 45 => 0x10ff806601c
  | 46 => 0xff006601d
  | 47 => 0x10ff806601c
  | 48 => 0x10ff806601c
  | 49 => 0x10ff806601c
  | 51 => 0x10ff806601c
  | 52 => 0x10ff806601d
  | 53 => 0x10ff806601c
  | 54 => 0x10ff806601d
  | 55 => 0x10ff806601c
  | 56 => 0x10ff806601d
  | 57 => 0x10ff806601c
  | 58 => 0x10ff806601c
  | 59 => 0x10ff806601d
  | 60 => 0x10ff806601c
  | 62 => 0x10ff806601d
  | 63 => 0x10ff806601c
  | 64 => 0x1000010ff806601c
  | 65 => 0x1000010ff806601c
  | 66 => 0x1000010ff806601c
  | 68 => 0x1000010ff806601c
  | 70 => 0x1000010ff806601c
  | 71 => 0x1000010ff806601c
  | 72 => 0x1000010ff806601c
  | 74 => 0x1000010ff806601c
  | 75 => 0x1000010ff806601c
  | 76 => 0x1000010ff806601c
  | 78 => 0x1000010ff806601c
  | 79 => 0x1000010ff806601c
  | 80 => 0x1000010ff806601c
  | 81 => 0x1000010ff806601c
  | 83 => 0x1000010ff806601c
  | 84 => 0x1000010ff806601c
  | 85 => 0x1000010ff806601c
  | 87 => 0x1000010ff806601c
  | 89 => 0x1000010ff806601c
  | 90 => 0x1000010ff806601c
  | 91 => 0x1000010ff806601c
  | 93 => 0x60000001000010ff806601c
  | 94 => 0x70000001000010ff806601c
  | 95 => 0x78000001000010ff806601c
  | 96 => 0x78000001000010ff806601c
  | 97 => 0x78000001000010ff806601c
  | 98 => 0x47c000001000010ff806601c
  | 100 => 0x78000001000010ff806601d
  | 102 => 0x1800000188e47c000001000010ff806601c
  | 103 => 0x78000001000010ff806601d
  | 105 => 0x18000001c8e47c000001000010ff806601c
  | 106 => 0x78000001000010ff806601d
  | 108 => 0x18000001e8e47c000001000010ff806601c
  | 109 => 0x18000001e8e47c000001000010ff806601c
  | 110 => 0x18000001e8e47c000001000010ff806601c
  | 112 => 0x18000031ffe47c000001000010ff806601c
  | 114 => 0x18000001e8e47c000001000010ff806601d
  | 116 => 0x18000031ffe47c000001000010ff806601c
  | 117 => 0x18000001e8e47c000001000010ff806601d
  | 118 => 0x18000031ffe47c000001000010ff806601c
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end directBind

namespace tupleDraw
def initialized : Nat → Nat
  | 3 => 0x60000001c0
  | 5 => 0x60000001c0
  | 7 => 0x60000001c0
  | 10 => 0x60000001c0
  | 12 => 0x1e0007001c0
  | 14 => 0x1e0007001c0
  | 15 => 0x1e0007001c0
  | 16 => 0x1e0007001c0
  | 17 => 0x1e0007001c0
  | 18 => 0x1e0007001c0
  | 19 => 0x7e3807001c0
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end tupleDraw

namespace productCubics
def initialized : Nat → Nat
  | 16 => 0x1
  | 17 => 0x6000007000000
  | 18 => 0x1e00e007000000
  | 19 => 0x1e00e007000000
  | 20 => 0x1e00e007000000
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end productCubics


end FormalProof4FHE.HasteBoots.HayateRustSource
