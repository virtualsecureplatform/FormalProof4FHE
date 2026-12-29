module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesLookup
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace lookup
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end lookup

namespace stacked
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end stacked

namespace algebra
def producers : MethodCode := ⟨fun
  | 24, 3 => some (.compare (.unary .length (.reg 30)) 0)
  | 32, 0 => some (.boolean)
  | 52, 2 => some (.boolean)
  | 64, 0 => some (.boolean)
  | 76, 0 => some (.boolean)
  | 82, 3 => some (.boolean)
  | 107, 2 => some (.tag)
  | 219, 1 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 27 => some (observation 29 (.compare (.unary .length (.reg 30)) 0))
  | 86 => some (observation 112 (.boolean))
  | 221 => some (observation 301 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end algebra

namespace stackedAlgebra
def producers : MethodCode := ⟨fun
  | 24, 3 => some (.compare (.unary .length (.reg 30)) 0)
  | 32, 0 => some (.boolean)
  | 52, 2 => some (.boolean)
  | 64, 0 => some (.boolean)
  | 76, 0 => some (.boolean)
  | 82, 3 => some (.boolean)
  | 107, 2 => some (.tag)
  | 219, 1 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 27 => some (observation 29 (.compare (.unary .length (.reg 30)) 0))
  | 86 => some (observation 112 (.boolean))
  | 221 => some (observation 301 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end stackedAlgebra


end FormalProof4FHE.HasteBoots.HayateRustSource
