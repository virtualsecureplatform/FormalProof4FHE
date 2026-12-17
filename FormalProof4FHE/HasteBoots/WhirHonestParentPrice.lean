module
public import FormalProof4FHE.HasteBoots.WhirHonestParentKernel
import all FormalProof4FHE.HasteBoots.WhirHonestWidePrice

@[expose] public section
/-! An 80-bit bound for the full producer and verifier, including scalar prequeries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentPrice
open WhirGateTransfer (budget)
open WhirHonestParentKernel (risk)
open WhirHonestWideChain (overhead)
noncomputable section

def bound : ℕ := 115000000000000

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem numeric :
    budget bound (2^94) + WhirCacheAgreement.risk bound + (overhead bound + (bound : ENNReal) * (1 / 2^130)) ≤
      1 / 2^80 := by
  refine (add_le_add le_rfl (add_le_add
    (WhirHonestWidePrice.minor bound (by decide)) le_rfl)).trans ?_
  unfold budget WhirLedgerTransfer.budget WhirBatchBridge.budget WhirLedgerCandidates.cost
    WhirPriorScalars.rate WhirCacheAgreement.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [bound,
    WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem full (pow18 : Bool) (n : ℕ) (hn : n ≤ 2^94) :
    risk pow18 bound n ≤ 1 / 2^80 := by
  have h : budget bound n ≤ budget bound (2^94) := by
    unfold budget WhirLedgerTransfer.budget WhirLedgerCandidates.cost WhirPriorScalars.rate
    gcongr
  exact (add_le_add (add_le_add h le_rfl)
    (add_le_add le_rfl (WhirHonestWidePrice.perQuery bound _ (by split <;> decide)))).trans numeric

end
end FormalProof4FHE.HasteBoots.WhirHonestParentPrice
