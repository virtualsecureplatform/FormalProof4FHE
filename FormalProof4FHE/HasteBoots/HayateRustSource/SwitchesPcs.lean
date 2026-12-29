module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesPcs
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace batchFold
def producers : MethodCode := ⟨fun
  | 2, 2 => some (.boolean)
  | 9, 0 => some (.boolean)
  | 50, 5 => some (.negative)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 53 => some (observation 91 (.negative))
  | _ => none), (fun
  | 4 => .dead
  | 6 => .dead
  | 11 => .dead
  | 20 => .dead
  | 21 => .dead
  | 25 => .zero
  | 39 => .dead
  | 42 => .zero
  | 45 => .zero
  | 48 => .zero
  | 50 => .zero
  | 52 => .zero
  | 54 => .dead
  | 57 => .zero
  | 58 => .zero
  | 59 => .zero
  | 60 => .zero
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end batchFold

namespace batchFoldPlain
def producers : MethodCode := ⟨fun
  | 2, 2 => some (.boolean)
  | 9, 0 => some (.boolean)
  | 40, 5 => some (.negative)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 43 => some (observation 75 (.negative))
  | _ => none), (fun
  | 4 => .dead
  | 6 => .dead
  | 11 => .dead
  | 28 => .dead
  | 29 => .dead
  | 32 => .zero
  | 35 => .zero
  | 38 => .zero
  | 40 => .zero
  | 42 => .zero
  | 44 => .dead
  | 47 => .zero
  | 48 => .zero
  | 49 => .zero
  | 50 => .zero
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end batchFoldPlain

namespace lift
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end lift

namespace plain
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plain

namespace liftChecks
def producers : MethodCode := ⟨fun
  | 5, 3 => some (.compare (.reg 14) 0)
  | 10, 2 => some (.boolean)
  | 15, 2 => some (.boolean)
  | 18, 2 => some (.boolean)
  | 21, 2 => some (.boolean)
  | 24, 2 => some (.boolean)
  | 27, 2 => some (.boolean)
  | 30, 2 => some (.boolean)
  | 33, 3 => some (.boolean)
  | 36, 4 => some (.boolean)
  | 40, 2 => some (.boolean)
  | 92, 0 => some (.boolean)
  | 115, 3 => some (.boolean)
  | 122, 3 => some (.boolean)
  | 130, 8 => some (.boolean)
  | 133, 3 => some (.compare (.reg 283) 1)
  | 150, 1 => some (.tag)
  | 160, 2 => some (.tag)
  | 176, 3 => some (.boolean)
  | 252, 3 => some (.compare (.reg 509) 1)
  | 254, 3 => some (.compare (.reg 511) 1)
  | 284, 3 => some (.boolean)
  | 333, 0 => some (.boolean)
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

end liftChecks

namespace plainChecks
def producers : MethodCode := ⟨fun
  | 2, 3 => some (.compare (.reg 12) 0)
  | 9, 2 => some (.boolean)
  | 16, 3 => some (.boolean)
  | 20, 2 => some (.boolean)
  | 24, 2 => some (.boolean)
  | 28, 2 => some (.boolean)
  | 31, 2 => some (.boolean)
  | 34, 2 => some (.boolean)
  | 52, 0 => some (.boolean)
  | 68, 2 => some (.boolean)
  | 72, 3 => some (.compare (.reg 138) 1)
  | 88, 6 => some (.tag)
  | 147, 3 => some (.compare (.reg 298) 1)
  | 149, 3 => some (.compare (.reg 300) 1)
  | 179, 3 => some (.boolean)
  | 212, 0 => some (.boolean)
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

end plainChecks

namespace liftOutsideFold
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end liftOutsideFold

namespace plainOutsideFold
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end plainOutsideFold

namespace liftChecksOutsideFold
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

end liftChecksOutsideFold

namespace plainChecksOutsideFold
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

end plainChecksOutsideFold


end FormalProof4FHE.HasteBoots.HayateRustSource
