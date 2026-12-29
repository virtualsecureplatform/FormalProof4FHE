module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist6
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace internalNode
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end internalNode

namespace helper97
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper97

namespace helper98
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper98

namespace helper99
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

end helper99

namespace helper100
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

end helper100

namespace helper101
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

end helper101

namespace helper102
def producers : MethodCode := ⟨fun
  | 56, 7 => some (.compare (.reg 149) 1)
  | 57, 3 => some (.compare (.reg 151) 1)
  | 79, 3 => some (.tag)
  | 124, 5 => some (.boolean)
  | 147, 3 => some (.compare (.unary .length (.reg 427)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 61 => some (observation 150 (.compare (.reg 151) 1))
  | 129 => some (observation 207 (.boolean))
  | 155 => some (observation 426 (.compare (.unary .length (.reg 427)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper102

namespace helper103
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

end helper103

namespace helper104
def producers : MethodCode := ⟨fun
  | 2, 0 => some (.compare (.reg 5) 1)
  | 18, 2 => some (.tag)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper104

namespace helper105
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper105

namespace helper106
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper106

namespace extensionFixed
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end extensionFixed

namespace tableCallback
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end tableCallback

namespace helper109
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

end helper109

namespace helper110
def producers : MethodCode := ⟨fun
  | 56, 7 => some (.compare (.reg 149) 1)
  | 57, 3 => some (.compare (.reg 151) 1)
  | 79, 6 => some (.compare (.reg 167) 1)
  | 124, 3 => some (.compare (.unary .length (.reg 310)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 61 => some (observation 150 (.compare (.reg 151) 1))
  | 85 => some (observation 166 (.compare (.reg 167) 1))
  | 130 => some (observation 309 (.compare (.unary .length (.reg 310)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper110

namespace helper111
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper111


end FormalProof4FHE.HasteBoots.HayateRustSource
