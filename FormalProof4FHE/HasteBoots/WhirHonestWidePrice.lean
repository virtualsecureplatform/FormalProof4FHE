module
public import FormalProof4FHE.HasteBoots.WhirHonestWideOpening

@[expose] public section
/-! Reserve separate space for collection even at the maximum verifier budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWidePrice
open WhirHonestWindowBridge (budget ledger linear)
open WhirHonestWideOpening (price)
open WhirHonestWideChain (overhead)
open WhirCausalQueries (sumPrice)
noncomputable section

def limit : ℕ := 19 * 2^42

theorem range : 2^46 + 3 * 2^42 = limit ∧ limit ≤ 2^128 := by decide

private theorem linearBound (b n : ℕ) (hn : b * n ≤ 2^140) :
    budget limit b n ≤ budget limit (2^46) (2^94) := by
  unfold budget ledger linear WhirPriorScalars.rate
  have regroup (x y : ℕ) :
      (x : ENNReal) * (↑(2^33 * y : ℕ) / WhirParameters.goldExt4Size) =
        ↑(2^33 * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
  rw [regroup b n,regroup (2^46) (2^94)]
  have joint : b * n ≤ 2^46 * 2^94 := hn
  gcongr

theorem query (g : ℕ) (grind : g = 17 ∨ g = 18) :
    WhirHonestAdaptiveRounds.price limit g ≤ (limit : ENNReal) * (1 / 2^130) := by
  have bound : sumPrice g ≤ 1 / 2^130 := by
    rcases grind with rfl | rfl <;> decide +kernel
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat] at h
  exact h

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem minor : overhead limit ≤ 1 / 2^110 := by
  unfold overhead WhirHonestWideChecks.recovery WhirHonestWideChecks.folds
    WhirCausalSafety.loss WhirCausalSafety.price WhirCausalOod.loss
    WhirPriorScalars.rate WhirCacheAgreement.risk WhirSeedPrefix.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [limit,WhirCausalOod.cap,LiftWhirAndGkr.bjListSize,WhirParameters.goldExt4Size,
    WhirParameters.goldilocksPrime]

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem numeric :
    budget limit (2^46) (2^94) + (overhead limit + (limit : ENNReal) * (1 / 2^130)) +
      1 / 2^107 ≤ 1 / 2^81 := by
  refine (add_le_add (add_le_add le_rfl (add_le_add minor le_rfl)) le_rfl).trans ?_
  unfold budget ledger linear WhirBatchBridge.budget WhirLedgerCandidates.cost
    WhirPriorScalars.rate WhirCacheAgreement.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [limit,WhirParameters.goldExt4Size,
    WhirParameters.goldilocksPrime]

theorem output (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^140) :
    price pow18 limit b n + 1 / 2^107 ≤ 1 / 2^81 := by
  exact (add_le_add (add_le_add (linearBound b n hn)
    (add_le_add le_rfl (query _ (by split <;> decide)))) le_rfl).trans numeric

theorem tail (n : ℕ) (small : n ≤ limit) :
    (n : ENNReal) * WhirHonestScalarLoss.loss 8 ≤ 1 / 2^107 := by
  have h : (n : ENNReal) ≤ 2^47 := by exact_mod_cast small.trans (by decide : limit ≤ 2^47)
  refine (mul_le_mul' h WhirHonestShortReserve.eight).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestWidePrice
