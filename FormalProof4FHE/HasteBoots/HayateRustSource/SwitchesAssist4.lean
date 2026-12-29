module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesAssist4
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace plainCube
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plainCube

namespace variableStep
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end variableStep

namespace liftCube
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end liftCube

namespace hiddenCube
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end hiddenCube

namespace plainContext
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plainContext

namespace helper69
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper69

namespace helper70
def producers : MethodCode := ⟨fun
  | 5, 3 => some (.compare (.reg 14) 0)
  | 133, 3 => some (.compare (.reg 283) 1)
  | 150, 1 => some (.tag)
  | 160, 2 => some (.tag)
  | 252, 3 => some (.compare (.reg 509) 1)
  | 254, 3 => some (.compare (.reg 511) 1)
  | 284, 3 => some (.boolean)
  | 355, 5 => some (.boolean)
  | 360, 1 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 138 => some (observation 282 (.compare (.reg 283) 1))
  | 258 => some (observation 510 (.compare (.reg 511) 1))
  | 287 => some (observation 899 (.boolean))
  | 362 => some (observation 573 (.boolean))
  | 367 => some (observation 940 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end helper70

namespace commitRoots
def producers : MethodCode := ⟨fun
  | 12, 3 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end commitRoots

namespace quadraticSteps
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end quadraticSteps

namespace helper73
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

end helper73

namespace proofOfWork
def producers : MethodCode := ⟨fun
  | 0, 4 => some (.compare (.reg 5) 0)
  | 1, 3 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end proofOfWork

namespace indices
def producers : MethodCode := ⟨fun
  | 0, 4 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end indices

namespace extensionPath
def producers : MethodCode := ⟨fun
  | 0, 4 => some (.tag)
  | 31, 5 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 35 => some (observation 51 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end extensionPath

namespace tablePaths
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end tablePaths

namespace liftContext
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end liftContext

namespace extensionCoin
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end extensionCoin


end FormalProof4FHE.HasteBoots.HayateRustSource
