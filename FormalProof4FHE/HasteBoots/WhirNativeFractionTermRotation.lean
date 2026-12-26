module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermColumns

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermRotation

open WhirGoldFour (K basis)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirNativeFractionAuxTop (limb)
open WhirNativeFractionAuxInner (parentRow fresh)
open WhirNativeFractionGateLocations (L R leftWidth rightWidth leftPad rightPad)
open WhirNativeFractionAliasTerms (aliasTerms)
open WhirGkrTerminal (Data Test equation offset point challenge req firstBit secondBit)
open WhirTerminalCircuit (Layout Region beginAt)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirTopFraction (Row)
open WhirUsedSources (Bank Id source)
open WhirPulled (Query base pulled)
open WhirHonestNativeSchema (blind switchBank)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {m n k h : ℕ} {s t : Setup} (a : Memory) (z : K)

open WhirHonestNativeSlots (lo mark side brColumn ksColumn)
open WhirHonestNativeLookup (brSizes ksSizes)
open WhirNativeFractionTermRead (compress)
open WhirPulled (lift)
variable (p y : K)

open WhirNativeFractionTermColumns (rotation)
theorem rotationAt (i : Fin brSizes.length) :
    p * compress y (fun j => pad a (15082 + 4*j.val)) (brColumn i) =
      eval a (rotation p y i.val) := by
  have digit (j : Fin 8) : 15082+4*(lo (side i) j).val =
      15082+32*(i.val/9)+4*j.val := by
    simp only [lo,side]
    omega
  have flag : 15082+4*(mark (side i)).val = 15146+4*(i.val/9) := by
    simp only [mark,side]
    omega
  unfold rotation brColumn
  dsimp only
  by_cases l : i.val%9 < 4
  · simp [l,show i.val%9 < 8 by omega,compress,Fin.sum_univ_succ,limb,eval_append,
      eval_scaled,eval_block,digit,flag]
    ring
  by_cases h : i.val%9 < 8
  · simp [h,l,compress,limb,eval_scaled,eval_block,digit]
  · simp [h,l,compress,Fin.sum_univ_succ,limb,eval_append,eval_scaled,eval_block,digit,flag,WhirPulled.lift]
    ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermRotation
