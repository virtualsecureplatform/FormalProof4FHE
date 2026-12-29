module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStatic
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExecute

@[expose] public section
/-!
# Follow the Goldilocks byte-view callback through the actual release copy
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStaticUse

open HayateRustUllbcHeap
open HayateRustUllbcStatic (image)
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcRvalue (step)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


/-- Run the block that copies the callback option and switches on its
    discriminant. Execute the destination block through its last
    assignment, stopping just before the next library call. -/
def loadCallback (lib : Service) (cleanup : Dispose) (mem : Heap) :
    Option (Nat × Datum × Datum) := do
  let bb ← source 159 18
  let (some j,after) ← HayateRustUllbcBlock.run lib cleanup 159 bb mem | none
  let next ← source 159 j
  let endMem ← next.body.foldlM step after
  return (j,after (.localSlot 20),endMem (.localSlot 22))
def bindCallback (cb : Nat) (mem : Heap) :=
  HayateRustUllbcStore.replace mem (.global 385) (image cb 385)

theorem copied (cb : Nat) (mem : Heap) (lib : Service) (cleanup : Dispose) :
    loadCallback lib cleanup (bindCallback cb mem) =
      some (19,.data 1322 (some 1) [.function cb],.function cb) := by
  rfl

theorem load (cb : Nat) (mem : Heap) (lib : Service) (cleanup : Dispose)
    (init : mem (.global 385) = image cb 385) :
    loadCallback lib cleanup mem =
      some (19,.data 1322 (some 1) [.function cb],.function cb) := by
  have eq : bindCallback cb mem = mem := by
    funext r
    unfold bindCallback HayateRustUllbcStore.replace
    split
    · subst r
      exact init.symm
    · rfl
  exact eq ▸ copied cb mem lib cleanup
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStaticUse
