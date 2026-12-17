module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamRouting
import all FormalProof4FHE.HasteBoots.WhirHonestWidePrice

@[expose] public section
/-! One combined budget for adaptive preparation, collection and verification. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointPrice
open WhirHonestWindowBridge (budget ledger linear)
open WhirHonestWideOpening (price)
open WhirHonestWideChain (overhead)
noncomputable section

def bound : ℕ := 181000000000000

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem numeric :
    budget bound (2^46) (2^94) + (overhead bound + (bound : ENNReal) * (1 / 2^130)) ≤
      7 / 2^83 := by
  refine (add_le_add le_rfl (add_le_add
    (WhirHonestWidePrice.minor bound (by decide)) le_rfl)).trans ?_
  unfold budget ledger linear WhirBatchBridge.budget WhirLedgerCandidates.cost
    WhirPriorScalars.rate WhirCacheAgreement.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [bound,
    WhirHonestTightPairs.limit,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem full (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^140) :
    price pow18 bound b n ≤ 7 / 2^83 :=
  (add_le_add (WhirHonestWidePrice.linearBound bound b n hn)
    (add_le_add le_rfl (WhirHonestWidePrice.perQuery bound _ (by split <;> decide)))).trans numeric

end
end FormalProof4FHE.HasteBoots.WhirHonestJointPrice
