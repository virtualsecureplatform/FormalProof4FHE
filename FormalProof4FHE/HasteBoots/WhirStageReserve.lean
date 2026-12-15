module
public import FormalProof4FHE.HasteBoots.WhirReviewBudget
public import FormalProof4FHE.HasteBoots.WhirStageAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageReserve
open WhirCausalVerifier (budget)
open WhirLiftFreeze (cost)
noncomputable section
variable {n gl gr : ℕ} (q : ℕ)

def units (n : ℕ) := if q * n ≤ 2^137 then 5 else 1

theorem compact (hq : q ≤ 2^46) (hn : n < 2^64) : units q n = 5 := by
  have h : q * n ≤ 2^137 := (Nat.mul_le_mul hq hn.le).trans (by decide +kernel)
  simp only [units,h,ite_true]

set_option exponentiation.threshold 512 in
/-- Account separately for stage checks and missing evidence. -/
theorem capacity (g : ℕ) (grind : 17 ≤ g) (hq : q ≤ 2^46) (hn : q * n ≤ 2^140)
    (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) : budget q n gl gr 19 1 g + (q : ENNReal) * (1 / 2^133) + (units q n : ENNReal) / 2^85 ≤ 1 / 2^81 := by
  let limit : ℕ := if q * n ≤ 2^137 then 2^91 else 2^94
  let fees (x y : ℕ) :=
    WhirGateTransfer.budget x y + WhirCacheAgreement.risk x + (x : ENNReal) * (1 / 2^174) +
      (x : ENNReal) * (1 / 2^171) + WhirCausalExtraction.cost 17 + (x : ENNReal) * (1 / 2^133) + (units q n : ENNReal) / 2^85
  have cap : fees (2^46) limit ≤ 1 / (2 : ENNReal)^81 := by
    unfold fees WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
      WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk WhirCausalExtraction.cost
    have nz : (WhirParameters.goldExt4Size : ENNReal) ≠ 0 :=
      by exact_mod_cast (by decide +kernel : WhirParameters.goldExt4Size ≠ 0)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
      ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
    unfold units limit
    split <;>
      norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  have mono : fees q n ≤ fees (2^46) limit := by
    unfold fees WhirGateTransfer.budget WhirLedgerTransfer.budget WhirBatchBridge.budget
      WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk
    have regroup (x y : ℕ) :
        (x : ENNReal) * (↑(2^33 * y : ℕ) / WhirParameters.goldExt4Size) =
          ↑(2^33 * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
      rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
    rw [regroup q n,regroup (2^46) limit]
    have joint : q * n ≤ 2^46 * limit := by
      unfold limit
      split
      · exact ‹q * n ≤ 2^137›
      · exact hn
    gcongr
  refine le_trans ?_ (mono.trans cap)
  unfold budget fees
  rw [add_assoc _ (WhirGkrBooks.risk ..) (cost q gl 19 + cost q gr 19)]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact add_le_add (add_le_add le_rfl (WhirLiftFreeze.numeric q gl gr (hq.trans (by decide)) hl hr))
    ((WhirCausalExtraction.scaled_le q g).trans (add_le_add le_rfl (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_left grind 67)) _)))


end
end FormalProof4FHE.HasteBoots.WhirStageReserve
