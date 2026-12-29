module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist1
public import FormalProof4FHE.HasteBoots.HayateRustInitialization

@[expose] public section
-- Generated from register assignments by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace matrixDigest
def initialized : Nat → Nat
  | 17 => 0x1
  | 18 => 0x1
  | 19 => 0x1
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end matrixDigest

namespace helper17
def initialized : Nat → Nat
  | 13 => 0x1
  | 16 => 0x1
  | 18 => 0x1
  | 44 => 0x1
  | 46 => 0x1
  | 53 => 0x1
  | 54 => 0x1
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper17

namespace helper18
def initialized : Nat → Nat
  | 1 => 0x6
  | 3 => 0x76
  | 5 => 0x76
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper18

namespace helper19
def initialized : Nat → Nat
  | 1 => 0x6
  | 3 => 0x76
  | 5 => 0x76
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper19

namespace helper20
def initialized : Nat → Nat
  | 1 => 0x18
  | 3 => 0x18
  | 5 => 0x18
  | 6 => 0x18
  | 7 => 0x18
  | 8 => 0x18
  | 9 => 0x18
  | 10 => 0x18
  | 12 => 0x19
  | 14 => 0x18
  | 15 => 0x19
  | 16 => 0x18
  | 17 => 0x18
  | 18 => 0x18
  | 20 => 0x80018
  | 22 => 0x18
  | 23 => 0x80018
  | 24 => 0x80018
  | 26 => 0x80018
  | 28 => 0x80018
  | 29 => 0x80018
  | 30 => 0x80018
  | 32 => 0x80018
  | 34 => 0x80018
  | 36 => 0x80018
  | 37 => 0x800080018
  | 38 => 0x800080018
  | 40 => 0x1800000000001c800080018
  | 42 => 0x800080018
  | 44 => 0x1800000000001c800080018
  | 46 => 0x800080018
  | 47 => 0x800080018
  | 50 => 0x800080018
  | 52 => 0x800080018
  | 54 => 0x800080018
  | 55 => 0x800080018
  | 56 => 0x800080018
  | 58 => 0x800080018
  | 59 => 0x800080018
  | 61 => 0x800080018
  | 62 => 0x800080018
  | 63 => 0x800080018
  | 64 => 0x800080018
  | 65 => 0x800080018
  | 67 => 0x800080018
  | 68 => 0x800080019
  | 69 => 0x800080018
  | 70 => 0x800080019
  | 71 => 0x800080019
  | 72 => 0x800080019
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper20

namespace helper21
def initialized : Nat → Nat
  | 21 => 0x1
  | 23 => 0x1
  | 24 => 0x1
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper21

namespace helper22
def initialized : Nat → Nat
  | 1 => 0x2
  | 3 => 0x8000000042
  | 5 => 0x8000000042
  | 6 => 0x8000000042
  | 7 => 0x8000000042
  | 8 => 0x8000000042
  | 9 => 0x8000000042
  | 10 => 0x8000000042
  | 12 => 0x8000000043
  | 14 => 0x8000000042
  | 15 => 0x8000000043
  | 16 => 0x8000000042
  | 17 => 0x8000000043
  | 19 => 0x8000000042
  | 21 => 0x8000000042
  | 22 => 0x8000000042
  | 23 => 0x8000000042
  | 24 => 0x8000000042
  | 25 => 0x8000000042
  | 26 => 0x8000000042
  | 27 => 0x8000000042
  | 28 => 0x8000000042
  | 30 => 0x8000000042
  | 31 => 0x8000000043
  | 32 => 0x8000000042
  | 33 => 0x8000000042
  | 34 => 0x8000000043
  | 35 => 0x8000000042
  | 36 => 0x8000000042
  | 37 => 0x8000000043
  | 38 => 0x8000000042
  | 39 => 0x8000000043
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper22

namespace inputBind
def initialized : Nat → Nat
  | 1 => 0xfc
  | 3 => 0x3cfc
  | 5 => 0x3cfc
  | 6 => 0x3cfc
  | 7 => 0x3cfc
  | 8 => 0x3cfc
  | 9 => 0x3cfc
  | 11 => 0x3cfd
  | 13 => 0x3cfc
  | 14 => 0x3cfd
  | 15 => 0x3cfc
  | 16 => 0x3cfc
  | 17 => 0x3cfc
  | 18 => 0x3cfc
  | 20 => 0x3cfd
  | 22 => 0x3cfc
  | 23 => 0x3cfd
  | 24 => 0x3cfc
  | 25 => 0x3cfc
  | 26 => 0x3cfd
  | 28 => 0x3cfc
  | 30 => 0x1f80000ffe000003cfc
  | 31 => 0x1f80000fff000003cfc
  | 32 => 0x1f80000fff800003cfc
  | 33 => 0x1f80000fff800003cfc
  | 34 => 0x1f80000fff800003cfc
  | 35 => 0x1f80008fffc00003cfc
  | 37 => 0x1f80000fff800003cfd
  | 39 => 0x1801fbffc8fffc00003cfc
  | 40 => 0x1f80000fff800003cfd
  | 43 => 0x1801fbffc8fffc00003cfc
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end inputBind

namespace knownPoint
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0x300000101c4
  | 5 => 0x300000101c4
  | 6 => 0x300000101c4
  | 7 => 0x300000101c4
  | 8 => 0x300000101c4
  | 9 => 0x300000101c4
  | 11 => 0x300000101c4
  | 12 => 0x300000101c5
  | 13 => 0x300000101c4
  | 14 => 0x300000101c5
  | 15 => 0x300000101c4
  | 17 => 0x300000101c4
  | 19 => 0x300000101c4
  | 20 => 0x300000101c4
  | 22 => 0x300600101c4
  | 24 => 0x301e00101c4
  | 26 => 0xf0fe80101c4
  | 27 => 0xf0fe80101c5
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end knownPoint

namespace switchOracles
def initialized : Nat → Nat
  | 1 => 0x6
  | 3 => 0x206
  | 5 => 0x206
  | 6 => 0x206
  | 7 => 0x206
  | 8 => 0x206
  | 9 => 0x206
  | 11 => 0x206
  | 12 => 0x207
  | 13 => 0x206
  | 14 => 0x206
  | 15 => 0x207
  | 16 => 0x206
  | 17 => 0x206
  | 18 => 0x207
  | 20 => 0x206
  | 22 => 0xe80206
  | 24 => 0xfc0206
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end switchOracles

namespace stackDigest
def initialized : Nat → Nat
  | 1 => 0x2
  | 3 => 0x10000000042
  | 5 => 0x10000000042
  | 6 => 0x10000000042
  | 7 => 0x10000000042
  | 8 => 0x10000000042
  | 9 => 0x10000000042
  | 10 => 0x10000000042
  | 12 => 0x10000000043
  | 14 => 0x10000000042
  | 15 => 0x10000000043
  | 17 => 0x31000001c042
  | 19 => 0x31000001c042
  | 20 => 0x31000001c042
  | 21 => 0x31000001c042
  | 22 => 0x31000001c042
  | 23 => 0x31000001c042
  | 24 => 0x31000001c042
  | 25 => 0x31400001c042
  | 26 => 0x31400001c043
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end stackDigest

namespace slotDigests
def initialized : Nat → Nat
  | 15 => 0xc0000e0000
  | 17 => 0xc0000e0000
  | 18 => 0xc0000e0000
  | 19 => 0xc0000e0000
  | 20 => 0xc0000e0000
  | 21 => 0xc0000e0000
  | 22 => 0xc0000e0000
  | 23 => 0xc0000e0000
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end slotDigests

namespace helper28
def initialized : Nat → Nat
  | 1 => 0x6
  | 3 => 0x6
  | 5 => 0x6
  | 6 => 0x6
  | 8 => 0x6
  | 11 => 0x6
  | 12 => 0x6
  | 13 => 0x6
  | 14 => 0x6
  | 15 => 0x6
  | 16 => 0x6
  | 17 => 0x6
  | 18 => 0x6
  | 19 => 0x6
  | 20 => 0x6
  | 21 => 0x6
  | 23 => 0x6
  | 25 => 0x6
  | 26 => 0x6
  | 27 => 0x7
  | 28 => 0x6
  | 29 => 0x6
  | 30 => 0x6
  | 31 => 0x6
  | 32 => 0x7
  | 34 => 0x6
  | 35 => 0x6
  | 36 => 0x6
  | 38 => 0x7
  | 39 => 0x6
  | 40 => 0x6
  | 42 => 0x6
  | 43 => 0x6
  | 44 => 0x7
  | 46 => 0x6
  | 47 => 0x6
  | 48 => 0x6
  | 49 => 0x7
  | 51 => 0x6
  | 52 => 0x6
  | 53 => 0x6
  | 54 => 0x7
  | 55 => 0x6
  | 56 => 0x6
  | 57 => 0x6
  | 59 => 0x6
  | 60 => 0x6
  | 62 => 0x6
  | 63 => 0x6
  | 64 => 0x6
  | 65 => 0x6
  | 66 => 0x6
  | 68 => 0x7
  | 69 => 0x6
  | 70 => 0x6
  | 71 => 0x7
  | 72 => 0x6
  | 73 => 0x6
  | 75 => 0x7
  | 76 => 0x6
  | 77 => 0x6
  | 78 => 0x7
  | 80 => 0x6
  | 81 => 0x6
  | 82 => 0x6
  | 84 => 0x6
  | 85 => 0x6
  | 86 => 0x6
  | 88 => 0x400000600000000000000000000006
  | 89 => 0x400000600000000000000000000006
  | 90 => 0x400000600000000000000000000006
  | 91 => 0x400000600000000000000000000006
  | 92 => 0x400000600000000000000000000006
  | 94 => 0x400000600000000000000000000007
  | 95 => 0x400000600000000000000000000006
  | 96 => 0x400000600000000000000000000007
  | 98 => 0xc00080600000000000000000000006
  | 99 => 0xc00080600000000000000000000006
  | 100 => 0xc00080600000000000000000000006
  | 101 => 0xc00080600000000000000000000006
  | 102 => 0xc00080600000000000000000000006
  | 103 => 0xc00080600000000000000000000006
  | 105 => 0xc00080600000000000000000000007
  | 106 => 0xc00080600000000000000000000007
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper28

namespace knownLoop
def initialized : Nat → Nat
  | 17 => 0x1
  | 19 => 0x1
  | 20 => 0x1
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end knownLoop

namespace extractLoop
def initialized : Nat → Nat
  | 17 => 0x1
  | 19 => 0x1
  | 20 => 0x1
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end extractLoop

namespace directPreflight
def initialized : Nat → Nat
  | 1 => 0x1c
  | 3 => 0x5c
  | 4 => 0x5c
  | 5 => 0x5c
  | 6 => 0x5c
  | 8 => 0x15c
  | 10 => 0x5c
  | 11 => 0x15c
  | 12 => 0x15c
  | 14 => 0x15c
  | 16 => 0x15c
  | 17 => 0x15c
  | 18 => 0x15c
  | 20 => 0x15c
  | 22 => 0x15c
  | 23 => 0x15c
  | 24 => 0x15c
  | 26 => 0x15c
  | 28 => 0xc3e000015c
  | 30 => 0xfbe000015d
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end directPreflight


end FormalProof4FHE.HasteBoots.HayateRustSource
