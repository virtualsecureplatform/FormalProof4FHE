module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesSurface
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace callDirect
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end callDirect

namespace callBatch
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end callBatch

namespace callPrefix
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end callPrefix

namespace callWired
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end callWired


end FormalProof4FHE.HasteBoots.HayateRustSource
