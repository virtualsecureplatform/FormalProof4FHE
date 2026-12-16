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

def cap : ℕ := 101 * 2^40

theorem range : cap ≤ 2^128 := by decide

private theorem linearBound (b n r : ℕ) (hn : b * n ≤ 2^46 * r) :
    budget cap b n ≤ budget cap (2^46) r := by
  unfold budget ledger linear WhirPriorScalars.rate
  have regroup (x y : ℕ) :
      (x : ENNReal) * (↑(2^33 * y : ℕ) / WhirParameters.goldExt4Size) =
        ↑(2^33 * (x * y) : ℕ) / (WhirParameters.goldExt4Size : ENNReal) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_left_comm]
  rw [regroup b n,regroup (2^46) r]
  gcongr

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2000000 in
private theorem numeric (q r a : ℕ) (hq : q = cap)
    (cases : (r = 2^94 ∧ a = 5) ∨ (r = 2^89 ∧ a = 4)) :
    budget q (2^46) r + (overhead q + (q : ENNReal) * (1 / 2^130)) ≤
      (a : ENNReal) / 2^83 := by
  have h : q ≤ ceiling := by rw [hq]; decide
  refine (add_le_add le_rfl (add_le_add (WhirHonestWidePrice.minor q h) le_rfl)).trans ?_
  unfold budget ledger linear WhirBatchBridge.budget WhirLedgerCandidates.cost
    WhirPriorScalars.rate WhirCacheAgreement.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [hq,cap,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem full (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^140) :
    price pow18 cap b n ≤ 5 / 2^83 := by
  refine (add_le_add (linearBound b n (2^94) hn)
    (add_le_add le_rfl (WhirHonestWidePrice.perQuery cap _ (by split <;> decide)))).trans ?_
  simpa using numeric cap (2^94) 5 rfl (.inl ⟨rfl,rfl⟩)

theorem small (pow18 : Bool) (b n : ℕ) (hn : b * n ≤ 2^135) :
    price pow18 cap b n ≤ 1 / 2^81 := by
  refine (add_le_add (linearBound b n (2^89) hn)
    (add_le_add le_rfl (WhirHonestWidePrice.perQuery cap _ (by split <;> decide)))).trans
      ((numeric cap (2^89) 4 rfl (.inr ⟨rfl,rfl⟩)).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamPrice
