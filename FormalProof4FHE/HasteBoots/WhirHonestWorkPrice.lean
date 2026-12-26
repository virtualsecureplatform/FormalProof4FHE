module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkRecovery
public import FormalProof4FHE.HasteBoots.WhirHonestWindowBridge

@[expose] public section
/-! Separate prefix collisions and the four WHIR trials from the costs
that are negligible even across the full 128-bit command range. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkPrice
open WhirHonestWindowBridge (directBudget directLedger linear)
open WhirHonestWorkRecovery (overhead prefixCost)
open WhirHonestAdaptiveBridge (directCost)
open WhirSeedPrefix (risk)
noncomputable section

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2500000 in
private theorem small (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^128 + 2^120) :
    directBudget q q (2^22) + overhead q ≤
      (q : ENNReal) * (3 / 2^180) + prefixCost q := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have pos : (1 : ℝ) ≤ q := by exact_mod_cast lo
  have hi' := hi.trans (by decide : 2^128 + 2^120 ≤ (2 : ℕ)^129)
  have upper : (q : ℝ) ≤ 2^129 := by exact_mod_cast hi'
  have top : ((max q (2^16) : ℕ) : ℝ) ≤ 2^129 := by
    exact_mod_cast (max_le hi' (by decide : 2^16 ≤ (2:ℕ)^129))
  have cubic : (q : ℝ) * (q * ((max q (2^16) : ℕ) : ℝ)) ≤ q * (2^129 * 2^129) := by
    gcongr
  have square := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) q)
  have finite : prefixCost q ≠ ⊤ := by
    unfold prefixCost
    exact ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
  unfold directBudget directLedger directCost WhirForkCache.budget WhirSeedOrder.risk linear WhirLedgerCandidates.cost overhead
    WhirHonestWorkRecovery.recovery WhirHonestWideChecks.folds
    WhirCausalSafety.loss WhirCausalSafety.price WhirCausalOod.loss
    WhirPriorScalars.rate WhirCacheAgreement.risk
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨by finiteness,by finiteness⟩) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirHonestTightPairs.limit,WhirCausalOod.cap,LiftWhirAndGkr.bjListSize,
    WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  norm_num at cubic square
  linarith only [pos,cubic,square]

theorem residual (q n : ℕ) (size : n ≤ 2^22) (lo : 1 ≤ q) (hi : q ≤ 2^128 + 2^120) :
    directBudget q q n + overhead q ≤
      (q : ENNReal) * (3 / 2^180) + prefixCost q := by
  refine (add_le_add ?_ le_rfl).trans (small q lo hi)
  unfold directBudget directLedger linear WhirPriorScalars.rate
  gcongr

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkPrice
