module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesZero
public import FormalProof4FHE.HasteBoots.HayateRustInitialization

@[expose] public section
-- Generated from register assignments by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace zero
def initialized : Nat → Nat
  | 1 => 0xc
  | 3 => 0x6c
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end zero

namespace packedRounds
def initialized : Nat → Nat
  | 1 => 0x3c
  | 3 => 0x33c
  | 6 => 0x3bc
  | 8 => 0x3bc
  | 9 => 0x3bc
  | 10 => 0x3bc
  | 11 => 0x23fc
  | 13 => 0x3bd
  | 14 => 0x1da3fc
  | 15 => 0x3bd
  | 16 => 0x1fe3fc
  | 17 => 0x3bd
  | 18 => 0x1fe3fc
  | 19 => 0x1fe3fc
  | 20 => 0x181fe3fc
  | 21 => 0x1fe3fc
  | 22 => 0x181fe3fc
  | 23 => 0x181fe3fc
  | 24 => 0x181fe3fc
  | 25 => 0x181fe3fc
  | 27 => 0x181fe3fd
  | 28 => 0x4181fe3fc
  | 29 => 0x181fe3fd
  | 31 => 0x1c4181fe3fc
  | 33 => 0x3e4181fe3fc
  | 35 => 0x3bd
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end packedRounds

namespace packedVisits
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0x4
  | 6 => 0x4
  | 9 => 0x4
  | 12 => 0x4
  | 14 => 0x4
  | 15 => 0x4
  | 16 => 0x4
  | 17 => 0x100004
  | 18 => 0x100004
  | 19 => 0x100004
  | 20 => 0x100004
  | 21 => 0x100004
  | 22 => 0x100004
  | 23 => 0x100004
  | 24 => 0x100004
  | 26 => 0x100005
  | 27 => 0x600000000000001c00100004
  | 28 => 0x100005
  | 29 => 0x1e000000000000f1c00100004
  | 30 => 0x100005
  | 32 => 0x1e000000000000f1c00100004
  | 33 => 0x100005
  | 35 => 0x1e000000000000f1c00100004
  | 36 => 0x100005
  | 37 => 0x1e000000000000f1c00100004
  | 38 => 0x1e000000000000f1c00100004
  | 40 => 0x1e000000000000f1c00100004
  | 41 => 0x1e000000000000f1c00100004
  | 42 => 0x1e000000000000f1c00100004
  | 43 => 0x1e000000000000f1c00100004
  | 44 => 0x1e000000000000f1c00100004
  | 45 => 0x1e000000000000f1c00100004
  | 46 => 0x1e000000000000f1c00100004
  | 48 => 0x1e000000000000f1c00100005
  | 50 => 0x1e000000000000f1c00100004
  | 51 => 0x1e000000000000f1c00100005
  | 53 => 0x1e000000000000f1c00100004
  | 54 => 0x1e000000000000f1c00100005
  | 56 => 0x1e000000000000f1c00100004
  | 57 => 0x1e000000000000f1c00100004
  | 58 => 0x1e000000000000f1c00100005
  | 59 => 0x1e000000000000f1c00100004
  | 61 => 0x1e000000000000f1c00100005
  | 62 => 0x1e000000000000f1c00100004
  | 63 => 0x1e000000000000f1c00100005
  | 64 => 0x1e000000000000f1c00100004
  | 65 => 0x4
  | 66 => 0x100005
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end packedVisits

namespace round
def initialized : Nat → Nat
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end round

namespace zeroRounds
def initialized : Nat → Nat
  | 1 => 0xc
  | 3 => 0x28c
  | 6 => 0x2cc
  | 7 => 0x2cc
  | 8 => 0x2cc
  | 9 => 0x2cc
  | 10 => 0x22ec
  | 12 => 0x2cd
  | 13 => 0x3b22ec
  | 14 => 0x2cd
  | 15 => 0x3f22ec
  | 16 => 0x2cd
  | 17 => 0x3f22ec
  | 18 => 0x3f22ec
  | 19 => 0x3f22ec
  | 20 => 0x3f22ec
  | 22 => 0x3f22ed
  | 23 => 0x143f22ec
  | 24 => 0x3f22ed
  | 26 => 0x1d0143f22ec
  | 28 => 0x1f4143f22ec
  | 29 => 0x1f6143f22ec
  | 30 => 0x1f6143f22ec
  | 31 => 0x1f6143f22ec
  | 32 => 0x11f7d43f22ec
  | 34 => 0x1f6143f22ed
  | 36 => 0x11f7d43f22ec
  | 37 => 0x1f6143f22ed
  | 40 => 0x11f7d43f22ec
  | 41 => 0x1f6143f22ed
  | 44 => 0x11f7d43f22ec
  | 45 => 0x11f7d43f22ec
  | 46 => 0x1f6143f22ed
  | 48 => 0x11f7d43f22ec
  | 50 => 0x11f7d43f22ed
  | 52 => 0x11f7d43f22ec
  | 53 => 0x11f7d43f22ed
  | 55 => 0xe000011f7d43f22ec
  | 56 => 0x11f7d43f22ed
  | 58 => 0x3f040011f7d43f22ec
  | 59 => 0x11f7d43f22ed
  | 60 => 0x3f060011f7d43f22ec
  | 61 => 0x11f7d43f22ed
  | 62 => 0x3f060011f7d43f22ec
  | 63 => 0x3f060011f7d43f22ec
  | 64 => 0x11f7d43f22ed
  | 65 => 0x83f070011f7d43f22ec
  | 67 => 0x3f060011f7d43f22ed
  | 68 => 0x83f070011f7d43f22ec
  | 70 => 0x3f060011f7d43f22ed
  | 71 => 0x3a83f070011f7d43f22ec
  | 74 => 0x3f060011f7d43f22ed
  | 75 => 0x3be83f070011f7d43f22ec
  | 78 => 0x3bfe83f070011f7d43f22ec
  | 79 => 0x3ffe83f070011f7d43f22ec
  | 81 => 0x3ffe83f070011f7d43f22ec
  | 83 => 0x3ffe83f070011f7d43f22ec
  | 85 => 0x3ffe83f070011f7d43f22ec
  | 87 => 0x3ffe83f070011f7d43f22ec
  | 88 => 0x3ffe83f070011f7d43f22ec
  | 89 => 0x3ffe83f070011f7d43f22ec
  | 90 => 0x2cd
  | 91 => 0x3ffe83f070011f7d43f22ec
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end zeroRounds

namespace checks
def initialized : Nat → Nat
  | 1 => 0x8
  | 3 => 0x8
  | 5 => 0x8
  | 6 => 0x8
  | 8 => 0x8
  | 11 => 0x8
  | 12 => 0x8
  | 13 => 0x80008
  | 14 => 0x80008
  | 15 => 0x80008
  | 16 => 0x80008
  | 17 => 0x80008
  | 18 => 0x80008
  | 19 => 0x80008
  | 21 => 0x80009
  | 23 => 0x80008
  | 24 => 0x80009
  | 27 => 0x80008
  | 28 => 0x80009
  | 32 => 0x80008
  | 33 => 0x80009
  | 36 => 0x200000080008
  | 38 => 0x200000080008
  | 39 => 0x200000080008
  | 40 => 0x200000080008
  | 41 => 0x200000080008
  | 42 => 0x200000080008
  | 44 => 0x200000080009
  | 45 => 0x200000080008
  | 46 => 0x200000080009
  | 47 => 0x200000080008
  | 48 => 0x200000080009
  | 49 => 0x200000080008
  | 51 => 0x200000080008
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end checks


end FormalProof4FHE.HasteBoots.HayateRustSource
