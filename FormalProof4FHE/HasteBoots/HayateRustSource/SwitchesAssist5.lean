module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist5
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace drawRows
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end drawRows

namespace helper81
def producers : MethodCode := ⟨fun
  | 0, 17 => some (.compare (.unary .length (.reg 10)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 3 => some (observation 9 (.compare (.unary .length (.reg 10)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper81

namespace multiPath
def producers : MethodCode := ⟨fun
  | 2, 3 => some (.compare (.unary .length (.reg 9)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 6 => some (observation 8 (.compare (.unary .length (.reg 9)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end multiPath

namespace helper83
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper83

namespace stackedBind
def producers : MethodCode := ⟨fun
  | 12, 1 => some (.compare (.named "algebra::extension::binomial_extension::impl::D#1") 0)
  | 62, 4 => some (.compare (.reg 60) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end stackedBind

namespace helper85
def producers : MethodCode := ⟨fun
  | 0, 17 => some (.compare (.unary .length (.reg 10)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 3 => some (observation 9 (.compare (.unary .length (.reg 10)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper85

namespace helper86
def producers : MethodCode := ⟨fun
  | 0, 17 => some (.compare (.unary .length (.reg 10)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 3 => some (observation 9 (.compare (.unary .length (.reg 10)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper86

namespace plainDigest
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plainDigest

namespace helper88
def producers : MethodCode := ⟨fun
  | 2, 3 => some (.compare (.reg 12) 0)
  | 68, 2 => some (.boolean)
  | 72, 3 => some (.compare (.reg 138) 1)
  | 88, 6 => some (.tag)
  | 147, 3 => some (.compare (.reg 298) 1)
  | 149, 3 => some (.compare (.reg 300) 1)
  | 179, 3 => some (.boolean)
  | 222, 1 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 76 => some (observation 137 (.compare (.reg 138) 1))
  | 153 => some (observation 299 (.compare (.reg 300) 1))
  | 183 => some (observation 472 (.boolean))
  | 226 => some (observation 513 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper88

namespace helper89
def producers : MethodCode := ⟨fun
  | 0, 17 => some (.compare (.unary .length (.reg 10)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 3 => some (observation 9 (.compare (.unary .length (.reg 10)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper89

namespace helper90
def producers : MethodCode := ⟨fun
  | 0, 16 => some (.tag)
  | 25, 5 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 28 => some (observation 58 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper90

namespace helper91
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper91

namespace helper92
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper92

namespace extensionHash
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end extensionHash

namespace helper94
def producers : MethodCode := ⟨fun
  | 18, 0 => some (.compare (.reg 28) 1)
  | 64, 2 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 69 => some (observation 136 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper94

namespace liftDigest
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end liftDigest


end FormalProof4FHE.HasteBoots.HayateRustSource
