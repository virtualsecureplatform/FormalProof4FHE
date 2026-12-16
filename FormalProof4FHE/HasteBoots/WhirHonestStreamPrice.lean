module
public import FormalProof4FHE.HasteBoots.WhirHonestWideOpening
import all FormalProof4FHE.HasteBoots.WhirHonestWidePrice

@[expose] public section
/-! Numerical cost of the primary verifier and the distinct-stream collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamPrice
open WhirHonestWindowBridge (budget ledger linear)
open WhirHonestWideOpening (price)
open WhirHonestWideChain (overhead)
open WhirHonestWidePrice (ceiling)
noncomputable section

def cap : ℕ := 110580000000000

theorem range : cap ≤ 2^128 := by decide

private theorem linearBound (b n r : ℕ) (hn : b * n ≤ 2^46 * r) :
    budget cap b n ≤ budget cap (2^46) r := by
  unfold budget ledger linear WhirPriorScalars.rate
  have regroup (x y : ℕ) :
      (x : ENNReal) * (↑(WhirHonestTightPairs.limit * y : ℕ) / WhirParameters.goldExt4Size) =
        ↑(WhirHonestTightPairs.limit * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
  rw [regroup b n,regroup (2^46) r]
  gcongr

/-- Use the four actual auxiliary coset prices before rounding. -/
theorem query (g : ℕ) (grind : g = 17 ∨ g = 18) :
    WhirHonestAdaptiveRounds.price cap g ≤ (cap : ENNReal) * (601 / (1000 * 2^130)) := by
  have bound : WhirCausalQueries.sumPrice g ≤ 601 / (1000 * 2^130) := by
    rcases grind with rfl | rfl <;> decide +kernel
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat] at h
  exact h

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem numeric :
    budget cap (2^46) (2^94) + (overhead cap + (cap : ENNReal) * (601 / (1000 * 2^130))) +
      (cap : ENNReal) * (1 / 2^174) ≤
      1 / 2^81 := by
  refine (add_le_add (add_le_add le_rfl (add_le_add
    (WhirHonestWidePrice.minor cap (by decide)) le_rfl)) le_rfl).trans ?_
  unfold budget ledger linear WhirBatchBridge.budget WhirLedgerCandidates.cost
    WhirPriorScalars.rate WhirCacheAgreement.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [cap,WhirHonestTightPairs.limit,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem withDelta (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^140) :
    price pow18 cap b n + (cap : ENNReal) * (1 / 2^174) ≤ 1 / 2^81 := by
  exact (add_le_add (add_le_add (linearBound b n (2^94) hn)
    (add_le_add le_rfl (query _ (by split <;> decide)))) le_rfl).trans numeric

theorem full (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^140) :
    price pow18 cap b n ≤ 1 / 2^81 :=
  (le_add_right le_rfl).trans (withDelta pow18 b n hn)

theorem small (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^135) :
    price pow18 cap b n ≤ 1 / 2^81 :=
  full pow18 b n (hn.trans (by decide))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamPrice
