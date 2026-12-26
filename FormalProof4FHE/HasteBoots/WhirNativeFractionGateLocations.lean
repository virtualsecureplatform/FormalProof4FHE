module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateInputs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateLocations
open WhirGateLayout (Expr Gate)
open WhirOtp (block scaled)
open WhirMultiProof (extValue)
open WhirGoldFour (K basis)
open WhirAuxBuilder (gate installed_gate)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeAllocation (equations gates Limits chain)
open WhirGkrTerminal (Data)
open WhirTopFraction (Row start masks)
open WhirNativeFractionEmptyGates (compiledGates vacant)
open WhirNativeFractionGateShape (Addresses top inner pair entry addresses zeroWord)
open WhirGkrCircuit (full allRows design)
open WhirTopCircuit (base)
open WhirHonestNativeJob (plan)
noncomputable section

open WhirNativeFractionGateInputs (topGate innerGate)
open WhirNativeTableLayout (rotationLength switchingLength)
abbrev L := br WhirHonestNativeComparisons.br
abbrev R := ks WhirHonestNativeComparisons.ks

theorem leftWidth : slots L.keys = 18 := WhirHonestNativeLookup.count _
theorem rightWidth : slots R.keys = 13 := WhirHonestNativeLookup.count _

theorem leftStart : start L = 4138 := by
  change 0 + WhirLookupLayout.length _ + 4 + WhirLookupTop.masks 20 = 4138
  rw [show WhirLookupLayout.length L.keys = 1534 from rotationLength]
  norm_num [WhirLookupTop.masks,Finset.sum_range_succ]

theorem rightStart : start R = 22463 := by
  change 21504 + WhirLookupLayout.length _ + 4 + WhirLookupTop.masks 10 = 22463
  rw [show WhirLookupLayout.length R.keys = 255 from switchingLength]
  norm_num [WhirLookupTop.masks,Finset.sum_range_succ]

theorem leftPad : masks L = 4642 := by
  rw [masks,leftStart,leftWidth]

theorem rightPad : masks R = 22827 := by
  rw [masks,rightStart,rightWidth]

variable (x : Data L) (y : Data R)
local notation "p" => plan x y
local notation "f" => compiledGates p

theorem leftTop (i : Row L) (j : Fin 5) :
    f (WhirTopFraction.product L (p).left.stage.top (p).left.stage.loc i j).idx =
      pair (top 4138 4642 i.val j.val) := by
  rw [← leftStart,← leftPad]
  exact (installed_gate (full p) (base (design p)) (allRows p)
    (.inl (.inl (i,j)))).trans (topGate _ _ _)

theorem rightTop (i : Row R) (j : Fin 5) :
    f (WhirTopFraction.product R (p).right.stage.top (p).right.stage.loc i j).idx =
      pair (top 22463 22827 i.val j.val) := by
  rw [← rightStart,← rightPad]
  exact (installed_gate (full p) (base (design p)) (allRows p)
    (.inl (.inr (i,j)))).trans (topGate _ _ _)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateLocations
