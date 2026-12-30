module
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcGlobals
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRvalue

@[expose] public section
/-!
# Execute release initializers before installing their static references
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStatic

open HayateRustUllbcHeap
open HayateRustSource (initializerSteps)
open HayateRustUllbcRvalue (step)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


def text (s : String) := Datum.pointer (.staticText s) (some s.utf8ByteSize)

def build (i : Nat) : Option Heap := do
  let steps ← initializerSteps i
  steps.foldlM step (fun _ => .vacant)

def value (i : Nat) : Option Datum := do
  let mem ← build i
  (mem (.localSlot 0)).present
def referenced (mem : Heap) (v : Datum) : Option (Datum × Option Nat) := do
  let addr ← v.target
  return (← addr.load mem,v.metadata)

def bytes (i : Nat) : Option (Datum × Option Nat) := do
  let mem ← build i
  referenced mem (mem (.localSlot 0))

theorem virtual_version : value 7 = some (.bits 16) := by rfl

theorem prefix_version : value 41 = some (.bits 17) := by rfl

theorem suite : value 17 = some (text "shake256-512-v1") := by rfl

theorem accumulator :
    bytes 96 = some (.array (textBytes "whir packed accumulator canonical linkage v1"),
      some 44) := by rfl

theorem relation :
    bytes 156 = some (.array (textBytes "HasteBoots whir canonical packed relation v1"),
      some 44) := by rfl

theorem pow_tag :
    bytes 324 = some (.array (textBytes "WHIR-POW-v2"),none) := by rfl
/-- The initializer for the slice callback is outside the extraction.
    Its source binds Some to the Goldilocks byte view on little-endian
    targets. The function token belongs to the external library. -/
def image (callback : Nat) : Nat → Datum
  | 4 => .bits 18446744069414584321
  | 5 => .bits 6
  | 7 => .bits 16
  | 17 => text "shake256-512-v1"
  | 41 => .bits 17
  | 96 => text "whir packed accumulator canonical linkage v1"
  | 156 => text "HasteBoots whir canonical packed relation v1"
  | 250 => .bits 18446744073709551615
  | 324 => .pointer (.staticText "WHIR-POW-v2") none
  | 385 => .data 1324 (some 1) [.function callback]
  | _ => .vacant

theorem initialized (callback : Nat) (mem : Heap) :
    value 7 = some (image callback 7) ∧ value 41 = some (image callback 41) ∧
    value 17 = some (image callback 17) ∧
    bytes 96 = referenced mem (image callback 96) ∧
    bytes 156 = referenced mem (image callback 156) ∧
    bytes 324 = referenced mem (image callback 324) :=
  ⟨virtual_version,prefix_version,suite,accumulator,relation,pow_tag⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStatic
