module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowBridge
public import FormalProof4FHE.HasteBoots.WhirHonestOuterGate

@[expose] public section
/-! Price only the linear test at the verifier budget. All other tests
continue to pay for the whole adaptive history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowPrice
open WhirHonestWindowBridge (budget ledger linear)
noncomputable section

def price (pow18 : Bool) (q b n : ℕ) := budget q b n +
  WhirRoundChain.price q (if pow18 then 18 else 17)

private theorem monotone (q b n : ℕ) (hq : q ≤ 2^46) (hn : b * n ≤ 2^140) :
    budget q b n ≤ WhirGateTransfer.budget (2^46) (2^94) := by
  refine le_trans ?_ (WhirHonestWindowBridge.leBudget (2^46) (2^94))
  unfold budget ledger linear WhirBatchBridge.budget
    WhirLedgerCandidates.cost WhirPriorScalars.rate WhirCacheAgreement.risk
  have regroup (x y : ℕ) :
      (x : ENNReal) * (↑(WhirHonestTightPairs.limit * y : ℕ) / WhirParameters.goldExt4Size) =
        ↑(WhirHonestTightPairs.limit * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
  rw [regroup b n,regroup (2^46) (2^94)]
  have joint : b * n ≤ 2^46 * 2^94 := hn
  gcongr

theorem numeric (pow18 : Bool) (q b n : ℕ) (hq : q ≤ 2^46) (hn : b * n ≤ 2^140) :
    price pow18 q b n ≤ 1 / 2^81 := by
  refine le_trans ?_ (WhirHonestOuterGate.numeric pow18 (2^46) (2^94) le_rfl (by decide))
  apply add_le_add (monotone q b n hq hn)
  unfold WhirRoundChain.price WhirCausalQueries.cost
  exact min_le_min le_rfl (add_le_add (add_le_add le_rfl
    (mul_le_mul' (Nat.cast_le.mpr hq) le_rfl)) le_rfl)

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowPrice
