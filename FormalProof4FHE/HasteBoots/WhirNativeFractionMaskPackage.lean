module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskFlat

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskPackage

open WhirGoldFour (K)
open WhirOtp (Terms Memory block eval joined pad scaled wire rowPad eval_wire
  eval_scaled eval_joined eval_block)
open WhirStageWeights (eval_append Fits usable)
open WhirNativeFractionAuxTop (limb)
open WhirStageExecution (Trace)
open WhirStageReader (Spec Message Package check)
open WhirStageAllocation (leftSlot rightSlot)
open WhirStageWire (claim rows crosses)
open WhirNativeFractionAuxStage (masks)
open WhirNativeFractionAuxSplit (term)
noncomputable section

variable {p r : ℕ} (a : Memory) (z g : K) (off : ℕ)

open WhirNativeFractionMaskRows (Flat compiled bank)
open WhirNativeFractionMaskFlat (resized sampled retarget)
open WhirNativeFractionTermPackage (residual)
open WhirNativeFractionAuxTerminal (lifts)
open WhirLookupRegistration (Setup)
open WhirStageReader (resize make)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
variable {q n m k u : ℕ} {s t : Setup} {l : Spec p r} {h : Spec q u}

variable (v : Package l h s t n m k)

def traces := (v.left.payload.out,v.right.payload.out)

structure Placed : Prop where
  rotation : Flat l 29000
  switching : Flat h 30000
  left : (leftSlot v.job v.space).val = 203
  right : (rightSlot v.job v.space).val = 262330

def column (z : K) (pair : Trace r × Trace u) :=
  bank 29000 (z^204) pair.1 ++ bank 30000 (z^262331) pair.2

set_option maxHeartbeats 60000 in
theorem emitted (layout : Placed v) :
    masks a z v.job v.space (check _ v.left.payload) (check _ v.right.payload) =
      eval a (column z (traces v)) := by
  rw [column,traces,eval_append,masks,term,term,layout.left,layout.right]
  exact congrArg₂ (· + ·)
    (compiled a (z^204) 29000 _ (resized _ v.leftWidth layout.rotation) _)
    (compiled a (z^262331) 30000 _ (resized _ v.rightWidth layout.switching) _)

theorem summed (layout : Placed v) :
    residual a z v = eval a (column z (traces v)) + lifts a z (make v) := by
  rw [WhirNativeFractionTermPackage.residual,emitted a z v layout,add_comm]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskPackage
