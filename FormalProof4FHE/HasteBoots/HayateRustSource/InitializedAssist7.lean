module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist7
public import FormalProof4FHE.HasteBoots.HayateRustInitialization

@[expose] public section
-- Generated from register assignments by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace helper112
def initialized : Nat → Nat
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper112

namespace helper113
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0x3c
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper113

namespace helper114
def initialized : Nat → Nat
  | 1 => 0x4
  | 3 => 0x3c
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper114

namespace tableWorker
def initialized : Nat → Nat
  | 1 => 0x1e
  | 3 => 0x1e
  | 5 => 0xe0000003f001e
  | 7 => 0xe0000003f801e
  | 9 => 0xe0000003fc01e
  | 10 => 0xe0000003fc01e
  | 11 => 0xe0000003fc01e
  | 12 => 0xe0000003fc01e
  | 13 => 0xe0000103fe01e
  | 15 => 0xe0000003fc01f
  | 17 => 0xe001d903fe01e
  | 18 => 0xe0000003fc01f
  | 20 => 0xe001f903fe01e
  | 21 => 0xe0000003fc01f
  | 22 => 0xe001fb03fe01e
  | 23 => 0xe001fb03fe01e
  | 24 => 0xe001fb03fe01e
  | 25 => 0xe001fb03fe01e
  | 26 => 0xe201fb03fe01e
  | 27 => 0xe201fb03fe01e
  | 28 => 0xe201fb03fe01e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end tableWorker

namespace helper116
def initialized : Nat → Nat
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper116

namespace helper117
def initialized : Nat → Nat
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end helper117

namespace tableLeaves
def initialized : Nat → Nat
  | 1 => 0x92
  | 3 => 0x92
  | 5 => 0x92
  | 7 => 0x92
  | 8 => 0x92
  | 9 => 0x92
  | 10 => 0x92
  | 12 => 0x92
  | 14 => 0x93
  | 16 => 0x92
  | 18 => 0x92
  | 21 => 0x92
  | 24 => 0x92
  | 26 => 0x92
  | 27 => 0x92
  | 29 => 0x92
  | 30 => 0x92
  | 31 => 0x92
  | 32 => 0x92
  | 33 => 0x92
  | 34 => 0x92
  | 36 => 0x93
  | 37 => 0x600000000092
  | 38 => 0x93
  | 39 => 0x18600000000092
  | 40 => 0x93
  | 41 => 0x18600000000092
  | 42 => 0x18600000000092
  | 43 => 0x18600000000092
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end tableLeaves

namespace tableBlock
def initialized : Nat → Nat
  | 1 => 0x3e
  | 2 => 0x7e
  | 3 => 0x7e
  | 5 => 0x3fe
  | 6 => 0x87e
  | 7 => 0x87e
  | 9 => 0x787e
  | 11 => 0x87e
  | 12 => 0x87e
  | _ => 0

theorem assigned_before_use :
    HayateRustInitialization.valid registers partition blocks initialized = true :=
  by decide +kernel

end tableBlock


end FormalProof4FHE.HasteBoots.HayateRustSource
