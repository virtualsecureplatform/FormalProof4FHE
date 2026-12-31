module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupResult
public import FormalProof4FHE.HasteBoots.HayateJointNoticeBorrow

@[expose] public section
/-! Instantiate all reads with the projected directory. The witness-group test returns true exactly for the delayed-header predicate, including at malformed input lengths. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
open NativeBatch.Engine
open NativeRootMessage (Digest)
namespace Raw.Group
open Vectors (Descriptors)
open Notice.Borrow (descriptor loop)
open HayateDelayed (Plan)

variable (d : Descriptors) (e : HayateDelayed.Plan) (late : ℕ)

def load : Args where
  trees := items bytes64 d.trees
  slots := ints d.slots
  counts := ints d.sizes
  early := e.early
  keys := e.keys
  late := late

theorem loaded : (load d e late).Loaded (descriptor d) := by
  constructor
  · intro i lt
    change i < d.trees.val.length at lt
    apply ofList_get
    simp only [descriptor,List.getElem?_eq_getElem lt,Option.getD_some]
  · intro i lt
    change i < d.slots.val.length at lt
    have eq := ofList_get (X := Item) (Cell.word ∘ Fin.val) d.slots.val
      (List.getElem?_eq_getElem lt)
    simpa only [descriptor,List.getElem?_eq_getElem lt,Option.getD_some] using! eq
  · intro i lt
    change i < d.sizes.val.length at lt
    have eq := ofList_get (X := Item) (Cell.word ∘ Fin.val) d.sizes.val
      (List.getElem?_eq_getElem lt)
    simpa only [descriptor,List.getElem?_eq_getElem lt,Option.getD_some] using! eq

theorem witness_iff :
    code.normal (load d e late).start = some (.flag true,()) ↔ loop d e late := by
  rw [Args.passed _ (descriptor d) d.trees.property (loaded d e late)]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _ ↔ _
  unfold loop
  simp only [and_assoc]
  rfl

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
