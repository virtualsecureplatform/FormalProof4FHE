module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesDispatch
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainEntry
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plainEntry

namespace liftEntry
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end liftEntry

namespace dispatch
def producers : MethodCode := ⟨fun
  | 4, 3 => some (.compare (.reg 12) 0)
  | 6, 3 => some (.compare (.reg 14) 0)
  | 54, 9 => some (.tag)
  | 57, 1 => some (.tag)
  | 58, 10 => some (.tag)
  | 61, 9 => some (.compare (.reg 134) 1)
  | 62, 9 => some (.compare (.reg 65) 0)
  | 63, 1 => some (.tag)
  | 64, 1 => some (.tag)
  | 71, 6 => some (.boolean)
  | 72, 6 => some (.boolean)
  | 76, 1 => some (.boolean)
  | 79, 1 => some (.boolean)
  | 151, 6 => some (.boolean)
  | 209, 0 => some (.tag)
  | 214, 0 => some (.tag)
  | 219, 0 => some (.tag)
  | 250, 17 => some (.boolean)
  | 252, 6 => some (.boolean)
  | 262, 6 => some (.boolean)
  | 318, 4 => some (.boolean)
  | 407, 6 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 69 => some (observation 133 (.compare (.reg 134) 1))
  | 70 => some (observation 64 (.compare (.reg 65) 0))
  | 160 => some (observation 117 (.boolean))
  | 261 => some (observation 511 (.boolean))
  | 273 => some (observation 556 (.boolean))
  | 328 => some (observation 368 (.boolean))
  | 412 => some (observation 803 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end dispatch

namespace plainEntryTrait
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plainEntryTrait

namespace liftEntryTrait
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end liftEntryTrait


end FormalProof4FHE.HasteBoots.HayateRustSource
