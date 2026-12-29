module
public import FormalProof4FHE.HasteBoots.HayateRustSource.WritesSnarks
public import FormalProof4FHE.HasteBoots.HayateRustSwitches

@[expose] public section
-- Generated from normal control flow by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustSwitches

set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace v16
def producers : MethodCode := ⟨fun
  | 19, 5 => some (.negative)
  | 23, 5 => some (.negative)
  | 30, 12 => some (.negative)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 22 => some (observation 19 (.negative))
  | 27 => some (observation 22 (.negative))
  | 34 => some (observation 25 (.negative))
  | _ => none), (fun
  | 11 => .dead
  | 12 => .dead
  | 15 => .zero
  | 18 => .zero
  | 23 => .dead
  | 25 => .dead
  | 29 => .dead
  | 30 => .dead
  | 32 => .zero
  | 35 => .dead
  | 44 => .dead
  | 47 => .zero
  | 50 => .zero
  | 54 => .zero
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end v16

namespace batch16
def producers : MethodCode := ⟨fun
  | 19, 5 => some (.negative)
  | 23, 5 => some (.negative)
  | 30, 12 => some (.negative)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 22 => some (observation 19 (.negative))
  | 27 => some (observation 22 (.negative))
  | 34 => some (observation 25 (.negative))
  | _ => none), (fun
  | 11 => .dead
  | 12 => .dead
  | 15 => .zero
  | 18 => .zero
  | 23 => .dead
  | 25 => .dead
  | 29 => .dead
  | 30 => .dead
  | 32 => .zero
  | 35 => .dead
  | 44 => .dead
  | 47 => .zero
  | 50 => .zero
  | 54 => .zero
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end batch16

namespace wired
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end wired

namespace v17
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end v17

namespace general
def producers : MethodCode := ⟨fun
  | 19, 5 => some (.negative)
  | 23, 5 => some (.negative)
  | 30, 12 => some (.negative)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 22 => some (observation 19 (.negative))
  | 27 => some (observation 22 (.negative))
  | 34 => some (observation 25 (.negative))
  | _ => none), (fun
  | 11 => .dead
  | 12 => .dead
  | 15 => .zero
  | 18 => .zero
  | 23 => .dead
  | 25 => .dead
  | 29 => .dead
  | 30 => .dead
  | 32 => .zero
  | 35 => .dead
  | 44 => .dead
  | 47 => .zero
  | 50 => .zero
  | 54 => .zero
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end general

namespace direct
def producers : MethodCode := ⟨fun
  | 244, 2 => some (.boolean)
  | 258, 0 => some (.tag)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 249 => some (observation 317 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end direct

namespace fused
def producers : MethodCode := ⟨fun
  | 5, 3 => some (.compare (.reg 14) 0)
  | 14, 2 => some (.boolean)
  | 19, 2 => some (.boolean)
  | 22, 2 => some (.boolean)
  | 25, 2 => some (.boolean)
  | 28, 2 => some (.boolean)
  | 31, 2 => some (.boolean)
  | 151, 2 => some (.boolean)
  | 159, 4 => some (.boolean)
  | 170, 2 => some (.boolean)
  | 336, 0 => some (.tag)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end fused

namespace prefixed
def producers : MethodCode := ⟨fun
  | 5, 3 => some (.compare (.reg 14) 0)
  | 10, 7 => some (.boolean)
  | 78, 2 => some (.boolean)
  | 82, 2 => some (.boolean)
  | 87, 2 => some (.boolean)
  | 179, 2 => some (.boolean)
  | 183, 4 => some (.boolean)
  | 194, 2 => some (.boolean)
  | 344, 2 => some (.copyPresence)
  | 452, 0 => some (.tag)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end prefixed

namespace hadamard
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end hadamard

namespace relation
def producers : MethodCode := ⟨fun
  | 0, 44 => some (.compare (.unary .length (.reg 6)) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 3 => some (observation 5 (.compare (.unary .length (.reg 6)) 0))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end relation

namespace accumulator
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end accumulator

namespace monomial
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end monomial

namespace prefixMono
def producers : MethodCode := ⟨fun
  | 0, 50 => some (.compare (.reg 10) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end prefixMono

namespace pair
def producers : MethodCode := ⟨fun
  | 32, 0 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 37 => some (observation 38 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end pair

namespace batchPair
def producers : MethodCode := ⟨fun
  | 0, 36 => some (.compare (.reg 8) 0)
  | 5, 2 => some (.boolean)
  | 11, 2 => some (.boolean)
  | 25, 2 => some (.boolean)
  | 43, 3 => some (.compare (.reg 56) 0)
  | 186, 1 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end batchPair

namespace single
def producers : MethodCode := ⟨fun
  | 24, 0 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 28 => some (observation 28 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end single

namespace batchSingle
def producers : MethodCode := ⟨fun
  | 0, 34 => some (.compare (.reg 7) 0)
  | 5, 2 => some (.boolean)
  | 11, 2 => some (.boolean)
  | 25, 2 => some (.boolean)
  | 168, 1 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end batchSingle

namespace handoff
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end handoff

namespace handoffs
def producers : MethodCode := ⟨fun
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end handoffs

namespace key
def producers : MethodCode := ⟨fun
  | 272, 2 => some (.boolean)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | 277 => some (observation 317 (.boolean))
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end key

namespace keyBatch
def producers : MethodCode := ⟨fun
  | 2, 3 => some (.compare (.reg 11) 0)
  | _, _ => none⟩

def branches : Certificate := ⟨(fun
  | _ => none), (fun
  | _ => .free)⟩

theorem conditional :
    HayateRustSwitches.valid registers blocks producers branches = true :=
  by decide +kernel

end keyBatch


end FormalProof4FHE.HasteBoots.HayateRustSource
