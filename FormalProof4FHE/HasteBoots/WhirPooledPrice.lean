module
public import FormalProof4FHE.HasteBoots.WhirPooledMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledPrice

open InputIndexedOracle MeasureTheory
open WhirPooledReduction (overhead)
open WhirPooledBridge (budget)
open WhirHonestWindowBridge (linear)
open WhirPooledTrial (mass)
open WhirPooledExpected (rate)
noncomputable section

def allowance (q : ℕ) := (q : ENNReal) / 2^202
def base : ENNReal := 8471 / 10000 / 2^128
def trial : ENNReal := 1502 / 10000 / 2^128
def combined : ENNReal := 9973 / 10000 / 2^128

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 4000000 in
private theorem numeric (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^128 + 2^48)
    (v : ENNReal) (finite : v ≠ ⊤) :
    budget q q (2^22) v + overhead q v ≤ allowance q + v * base := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have pos : (1 : ℝ) ≤ q := by exact_mod_cast lo
  have hi' := hi.trans (by decide : 2^128 + 2^48 ≤ (2 : ℕ)^129)
  have upper : (q : ℝ) ≤ 2^129 := by exact_mod_cast hi'
  have top : ((max q (2^16) : ℕ) : ℝ) ≤ 2^129 := by
    exact_mod_cast (max_le hi' (by decide : 2^16 ≤ (2:ℕ)^129))
  have cubic : (q : ℝ) * (q * ((max q (2^16) : ℕ) : ℝ)) ≤ q * (2^129 * 2^129) := by
    gcongr
  have square := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) q)
  have vp : 0 ≤ v.toReal := ENNReal.toReal_nonneg
  unfold allowance base budget WhirPooledBridge.ledger WhirPooledBridge.price
    WhirForkCache.budget WhirSeedOrder.risk linear WhirLedgerCandidates.cost overhead
    WhirPooledReduction.recovery WhirPooledSeed.rate WhirPooledChecks.price
    WhirCausalSafety.loss WhirCausalSafety.price WhirPooledPoint.price
    WhirPriorScalars.rate WhirCacheAgreement.risk
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨by finiteness,by finiteness⟩) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [WhirHonestTightPairs.limit,WhirCausalOod.cap,LiftWhirAndGkr.bjListSize,
    WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]
  norm_num at cubic square
  linarith only [pos,cubic,square,vp]


theorem trials (g : ℕ) (h : g = 17 ∨ g = 18) : rate g ≤ trial := by
  have le : WhirCausalQueries.sumPrice g ≤ 1502 / 10000 / 2^128 := by
    rcases h with rfl|rfl <;> decide +kernel
  have r := WhirRomSecurity.ofReal_rat_le_of_le le
  push_cast at r
  simp (disch := positivity) only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow] at r
  exact r

theorem total (pow18 : Bool) (q n : ℕ) (size : n ≤ 2^22)
    (lo : 1 ≤ q) (hi : q ≤ 2^128 + 2^48) (v : ENNReal) (finite : v ≠ ⊤)
    (D : World → ℕ) (le : v ≤ mass law D) :
    WhirPooledMachine.risk pow18 q n v D ≤ allowance q + mass law D * combined := by
  have main : budget q q n v + overhead q v ≤ allowance q + v * base := by
    refine (add_le_add ?_ le_rfl).trans (numeric q lo hi v finite)
    unfold budget WhirPooledBridge.ledger linear WhirPriorScalars.rate
    gcongr
  have sum : base + trial = combined := by
    unfold base trial combined
    rw [← ENNReal.add_div,← ENNReal.add_div]
    norm_num
  rw [WhirPooledMachine.risk,← add_assoc,← sum,mul_add,← add_assoc]
  exact add_le_add (main.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le bot_le)))
    (mul_le_mul_of_nonneg_left (trials _ (by split <;> simp)) bot_le)

end
end FormalProof4FHE.HasteBoots.WhirPooledPrice
