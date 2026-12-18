module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
public import FormalProof4FHE.HasteBoots.WhirHonestWorkPrice

@[expose] public section
/-! Keep the number of WHIR trials separate from the full machine
history so both budgets can be instantiated independently. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkScale
open WhirHonestWorkTrials (price)
open WhirCausalQueries (sumPrice)
open WhirSeedPrefix (risk)
open WhirHonestWindowBridge (directBudget)
open WhirHonestWorkRecovery (overhead prefixCost)
noncomputable section

def estimate (q t : ℕ) :=
  (q : ENNReal) * (3 / 2^180) + prefixCost q +
    (t : ENNReal) * (153 / (1000 * 2^128))

theorem trials (t g : ℕ) (grind : g = 17 ∨ g = 18) :
    price t g ≤ (t : ENNReal) * (153 / (1000 * 2^128)) := by
  have bound : 81 / 80 * sumPrice g ≤ 153 / (1000 * 2^128) := by
    rcases grind with rfl | rfl <;> decide +kernel
  unfold price WhirHonestWorkWeighted.effective
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  simp (disch := positivity) only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul, ENNReal.ofReal_pow] at h
  exact h

theorem combine (q n t g : ℕ) (size : n ≤ 2^22) (lo : 1 ≤ q) (hi : q ≤ 2^128 + 2^120)
    (grind : g = 17 ∨ g = 18) :
    directBudget q q n + (overhead q + price t g) ≤ estimate q t := by
  rw [← add_assoc]
  exact add_le_add (WhirHonestWorkPrice.residual q n size lo hi) (trials t g grind)

theorem fits (q t Q : ℕ)
    (h : (3000 * q + 153 * t * 2^52) * 2^76 + 2000 * q * q ≤ 1000 * Q * 2^128) :
    estimate q t ≤ (Q : ENNReal) / 2^128 := by
  have r : (3000 * (q : ℝ) + 153 * t * 2^52) * 2^76 + 2000 * q * q ≤ 1000 * Q * 2^128 := by
    exact_mod_cast h
  unfold estimate prefixCost
  refine (add_le_add (add_le_add le_rfl (min_le_left _ _)) le_rfl).trans ?_
  unfold risk
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  linarith only [r]

theorem large (q Q : ℕ) (room : 1000 * q ≤ 1040 * Q) :
    estimate q q ≤ (Q : ENNReal) / 2^128 := by
  have r : 1000 * (q : ℝ) ≤ 1040 * Q := by exact_mod_cast room
  unfold estimate prefixCost
  refine (add_le_add (add_le_add le_rfl (min_le_right _ _)) le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  linarith only [r,Nat.cast_nonneg (α := ℝ) q]

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkScale
