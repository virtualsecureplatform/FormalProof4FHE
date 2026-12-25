module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateShape

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateInputs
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

variable {s : Setup} {m n : ℕ}

theorem topGate (loc : WhirTopFraction.Placement s n m) (i : Row s) (j : Fin 5) :
    gate (WhirTopFraction.product s ⟨0,0,0,0⟩ loc i j) =
      pair (top (start s) (masks s) i.val j.val) := by
  fin_cases j <;>
    simp only [gate,WhirTopFraction.product,WhirTopFraction.cells,WhirTopFraction.left,
      WhirTopFraction.right,WhirTopFraction.slot,WhirAuxBuilder.input,Pi.zero_apply,zeroWord] <;> rfl

theorem innerGate (d : Data s) (off first : ℕ) (h : Limits (s := s) off first)
    (j : WhirGkrLayout.Index s) (i : Row s) (u : Fin 3) :
    gate (WhirGkrLayout.product (chain d off first h) j i u) =
      pair (inner (masks s + 20*slots s.keys) (WhirGkrLayout.ordinal j i) u.val) := by
  fin_cases u <;>
    simp only [gate,WhirGkrLayout.product,WhirGkrLayout.child,WhirAuxBuilder.input,chain,
      Pi.zero_apply,zeroWord] <;> rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateInputs
