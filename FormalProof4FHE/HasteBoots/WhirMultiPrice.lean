module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkScale

@[expose] public section
/-! Keep verifier observations out of the adversary's work counter.
Reserve one unit for the separate setup failure bound. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiPrice
open WhirHonestWorkScale (estimate fits)
noncomputable section

def Room (W V : ℕ) :=
  V ≤ 2^40 * W ∧ V ≤ 2^114 ∧ V * V ≤ 2^125 * W

theorem price (W V : ℕ) (lo : 256 ≤ W) (room : Room W V) :
    estimate (W + V) W ≤ ((W - 1 : ℕ) : ENNReal) / 2^128 := by
  obtain ⟨linear,top,square⟩ := room
  have unit : W - 1 + 1 = W := by omega
  by_cases small : W ≤ 2^120
  · apply fits
    have ww := Nat.mul_le_mul_left W small
    have wv := Nat.mul_le_mul_left W top
    linarith only [lo,linear,ww,wv,square,unit]
  · have h := WhirHonestWorkScale.large (W + V) (W-1) (by omega)
    refine le_trans ?_ h
    unfold estimate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right W V)) bot_le)

theorem volume (W V : ℕ) (linear : V ≤ 2^40 * W) (short : V ≤ 2^85) :
    Room W V := by
  refine ⟨linear,by omega,?_⟩
  have h := Nat.mul_le_mul short linear
  linarith only [h]

end
end FormalProof4FHE.HasteBoots.WhirMultiPrice
