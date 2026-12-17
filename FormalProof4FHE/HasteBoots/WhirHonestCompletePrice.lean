module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteClear

@[expose] public section
/-! Charge two main histories and one auxiliary history with a shared bound for all nonce searches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePrice
open NativeFields (goldilocksModulus)
open WhirHonestCompletionPrice (nine)
open WhirHonestScalarLoss (loss)
open WhirHonestRetryRisk (risk)
open WhirParameters (goldExt4Size)
noncomputable section

theorem numeric (fuel q e p t d m : ℕ)
    (hf : 9 ≤ fuel) (he : q * e ≤ 2^127) (hq : q ≤ t) (hp : p ≤ t)
    (ht : t ≤ 2^47) (hd : d ≤ 4) (hm : m ≤ 2^46) :
    (WhirHonestCompleteClear.risk fuel m + WhirHonestCompleteClear.risk fuel m) +
    ((risk q 1 e + (q : ENNReal) * loss fuel) +
      (((p : ENNReal) * loss fuel + p * (1 / goldExt4Size)) +
      (d * ((t : ENNReal) * loss fuel) + 15 / 2^133))) ≤ 1 / 2^128 := by
  have reciprocal : risk q 1 e ≤ ((2^127 : ℕ) : ENNReal) / goldExt4Size := by
    rw [risk,Nat.cast_one,one_mul,← mul_div_assoc,← Nat.cast_mul]
    gcongr
  have draw (n : ℕ) (le : n ≤ t) :
      (n : ENNReal) * loss fuel ≤ ((2^47 : ℕ) : ENNReal) * (1/2^183) :=
    mul_le_mul' (Nat.cast_le.mpr (le.trans ht)) (nine fuel hf)
  have main : WhirHonestCompleteClear.risk fuel m ≤ ((2^46 : ℕ) : ENNReal) * (1 / 2^183) +
      ((2^46 : ℕ) : ENNReal) * ((2^20 : ℕ) / (goldExt4Size : ENNReal)) :=
    add_le_add (mul_le_mul' (Nat.cast_le.mpr hm) (nine fuel hf))
      (mul_le_mul' (Nat.cast_le.mpr hm) le_rfl)
  refine (add_le_add (add_le_add main main) (add_le_add (add_le_add reciprocal (draw q hq))
    (add_le_add (add_le_add (draw p hp) (mul_le_mul' (Nat.cast_le.mpr (hp.trans ht)) le_rfl))
      (add_le_add (mul_le_mul' (Nat.cast_le.mpr hd) (draw t le_rfl)) le_rfl)))).trans ?_
  have nz : 0 < goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePrice
