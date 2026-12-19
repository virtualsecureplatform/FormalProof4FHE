module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionBetaTraffic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionShortWeight

open WhirGoldFour (K basis)
open WhirOtp (Terms block)
open WhirStageWeights (Fits dense install lane blind outside)
open WhirMultiplicity (Registration weight vector terms entry)
noncomputable section

variable (r : Registration) (s : Fin 4)

theorem atLane (i k : ℕ) (lo : k ≤ i) (hi : i < k + 4) :
    dense (block k) i = basis ⟨i-k,by omega⟩ := by
  have eq := lane k ⟨i-k,by omega⟩
  have same : k + (⟨i-k,by omega⟩ : Fin 4).val = i := Nat.add_sub_of_le lo
  rw [same] at eq
  exact eq

theorem pad (i : ℕ) (lo : r.length ≤ i) (hi : i < r.length + 4)
    (sep : r.length + 4 ≤ blind s) :
    vector r s i = basis ⟨i-r.length,by omega⟩ := by
  have fit : Fits r.length (terms r 0) := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    change 0 + j.val < r.length
    simpa only [Nat.zero_add] using j.isLt
  have both : dense (terms r 0 ++ block r.length) i =
      dense (terms r 0) i + dense (block r.length) i := by simp [dense]
  rw [vector,install,ite_eq_right (by omega),both,outside fit lo,zero_add,atLane i _ lo hi]

theorem blindBasis (i : ℕ) (lo : blind s ≤ i) (hi : i < blind s + 4) :
    vector r s i = basis ⟨i-blind s,by omega⟩ := by
  rw [vector,install,ite_eq_left ⟨lo,hi⟩,atLane i _ lo hi]

theorem gap (i : ℕ) (lo : r.length + 4 ≤ i) (out : ¬ (blind s ≤ i ∧ i < blind s + 4)) :
    vector r s i = 0 := by
  have fit : Fits (r.length+4) (terms r 0 ++ block r.length) := by
    refine WhirStageWeights.fits_append ?_ (WhirStageWeights.fits_block le_rfl)
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    change 0 + j.val < r.length+4
    omega
  rw [vector,install,ite_eq_right out]
  exact outside fit lo

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionShortWeight
