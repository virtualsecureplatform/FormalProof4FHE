module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateOrder

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateExact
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
open WhirNativeFractionGateLocations
open WhirGkrLayout (Index ordinal product gateAt gateRange)
variable (x : Data L) (y : Data R)
local notation "p" => plan x y
local notation "f" => compiledGates p

open WhirNativeFractionGateOrder (leftInner rightInner lastGates position)

theorem initial (k : Fin 1745) : f k = entry k.val := by
  unfold entry addresses
  split_ifs with lt0 lt1 lt2 lt3
  · let i : Row L := ⟨k.val/5,Nat.lt_of_lt_of_le (show k.val/5 < 18 by omega) leftWidth.ge⟩
    let j : Fin 5 := ⟨k.val%5,Nat.mod_lt _ (by decide)⟩
    have eq : k = (WhirTopFraction.product L (p).left.stage.top (p).left.stage.loc i j).idx :=
      Fin.ext (show k.val = 0+5*(k.val/5) + k.val%5 by omega)
    exact (congrArg (compiledGates p) eq).trans (leftTop x y i j)
  · let u : Fin 3 := ⟨(k.val-90)%3,Nat.mod_lt _ (by decide)⟩
    obtain ⟨j,i,e⟩ := position L ((k.val-90)/3) (by rw [leftWidth]; decide)
      (by rw [leftWidth]; change _ < 20*18; omega)
    have eq : k = (product (p).left j i u).idx := by
      apply Fin.ext
      change k.val = 0+5*slots L.keys + 3*ordinal j i + (k.val-90)%3
      rw [leftWidth,e]
      omega
    rw [← e]
    exact (congrArg (compiledGates p) eq).trans (leftInner x y j i u)
  · let i : Row R := ⟨(k.val-1170)/5,
      Nat.lt_of_lt_of_le (show (k.val-1170)/5 < 13 by omega) rightWidth.ge⟩
    let j : Fin 5 := ⟨(k.val-1170)%5,Nat.mod_lt _ (by decide)⟩
    have eq : k = (WhirTopFraction.product R (p).right.stage.top (p).right.stage.loc i j).idx :=
      Fin.ext (show k.val = 1170+5*((k.val-1170)/5) + (k.val-1170)%5 by omega)
    exact (congrArg (compiledGates p) eq).trans (rightTop x y i j)
  · let u : Fin 3 := ⟨(k.val-1235)%3,Nat.mod_lt _ (by decide)⟩
    obtain ⟨j,i,e⟩ := position R ((k.val-1235)/3) (by rw [rightWidth]; decide)
      (by rw [rightWidth]; change _ < 10*13; omega)
    have eq : k = (product (p).right j i u).idx := by
      apply Fin.ext
      change k.val = 1170+5*slots R.keys + 3*ordinal j i + (k.val-1235)%3
      rw [rightWidth,e]
      omega
    rw [← e]
    exact (congrArg (compiledGates p) eq).trans (rightInner x y j i u)
  · exact lastGates x y k (by omega)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateExact
