module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesRounds
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainStep
def producers : MethodCode := ⟨fun
  | 9, 2 => some (.boolean)
  | 16, 3 => some (.boolean)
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

end plainStep

namespace liftStep
def producers : MethodCode := ⟨fun
  | 9, 2 => some (.boolean)
  | 16, 3 => some (.boolean)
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

end liftStep

namespace beep
def producers : MethodCode := ⟨fun
  | 0, 16 => some (.compare (.reg 11) 0)
  | 2, 3 => some (.compare (.unary .length (.reg 13)) 0)
  | 3, 3 => some (.compare (.unary .length (.reg 15)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 6 => some (observation 12 (.compare (.unary .length (.reg 13)) 0))
  | 8 => some (observation 14 (.compare (.unary .length (.reg 15)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end beep

namespace liftStepOutsideFold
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

end liftStepOutsideFold

namespace plainStepOutsideFold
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

end plainStepOutsideFold


end FormalProof4FHE.HasteBoots.HayateRustSource
