module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionScore

@[expose] public section
/-! An exact completion test with one scalar charge and the reached-seed reserve. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedScore
open WhirHonestCompletionScore (scale score)
open WhirHonestScalarCount (base missing exactLoss tally)
open WhirHonestScalarLoss (loss)
open WhirHonestRetryRisk (risk)
open WhirParameters (goldExt4Size)
noncomputable section

variable (f q e p t : ℕ)

def price :=
  (risk q 1 e + (q : ENNReal) * loss f) +
    (((p : ENNReal) * loss f + p * (1 / goldExt4Size)) +
    ((t : ENNReal) * loss f + 1 / 2^133))

def fits := decide (score f q e p t 1 ≤ 31 * scale f)

private theorem scaled :
    price f q e p t * ((scale f : ENNReal) * 2^133) =
      (score f q e p t 1 : ENNReal) + 1 * scale f := by
  have pos : 0 < goldExt4Size := by decide +kernel
  have inv : (1 / (goldExt4Size : ENNReal)) * goldExt4Size = 1 :=
    ENNReal.div_mul_cancel (by positivity) (by finiteness)
  have nonce : (1 / 2^133 : ENNReal) * 2^133 = 1 :=
    ENNReal.div_mul_cancel (by positivity) (by finiteness)
  unfold price score risk scale
  rw [show (e : ENNReal) / goldExt4Size = e * (1 / (goldExt4Size : ENNReal)) by
    rw [← mul_div_assoc,mul_one],tally]
  push_cast
  calc
    _ = (((q*e + p : ENNReal)*((1 / goldExt4Size)*goldExt4Size)*(base : ENNReal)^f +
           (q + p + t : ENNReal)*(loss f * (base : ENNReal)^f)*goldExt4Size)*2^133 +
           (1 / 2^133 * 2^133)*(goldExt4Size * (base : ENNReal)^f)) := by ring
    _ = _ := by rw [inv,nonce,exactLoss,mul_one]; norm_num

theorem exactTest : fits f q e p t = true ↔ price f q e p t ≤ 1 / 2^128 := by
  have pos : 0 < scale f := by
    have h : 0 < goldExt4Size := by decide +kernel
    unfold scale base
    positivity
  have rhs : (1 / 2^128 : ENNReal) * ((scale f : ENNReal) * 2^133) = 32 * scale f := by
    rw [mul_left_comm,show (2 : ENNReal)^133 = 2^128 * 32 by
      rw [show (133 : ℕ) = 128+5 from rfl,pow_add]; norm_num,
      ← mul_assoc (1 / (2 : ENNReal)^128),ENNReal.div_mul_cancel (by positivity) (by finiteness),one_mul,mul_comm]
  rw [← ENNReal.mul_le_mul_iff_left
    (by positivity : (scale f : ENNReal) * 2^133 ≠ 0) (by finiteness),scaled,rhs,
    fits,decide_eq_true_eq]
  exact (show ∀ x y : ℕ, x ≤ 31 * y ↔
    (x : ENNReal) + 1*y ≤ 32*y from by
      intro x y
      norm_cast
      omega) _ _

theorem eight : fits 8 (2^18) (2^64) (2^19) (2^26 + 2^20) = true := by
  decide +kernel

theorem sevenTooShort (hf : f ≤ 7) (ht : 4*(2^17 * 128) ≤ t) :
    fits f q e p t = false := by
  have miss : fits 7 0 0 0 (4*(2^17 * 128)) = false := by decide +kernel
  have mono : loss 7 ≤ loss f := by
    unfold loss
    exact tsub_le_tsub_left (BudgetedUniformSequence.completion_monotone _ _
      (CanonicalCoefficientVector.scalar_law NativeFields.goldilocksModulus
        (by decide +kernel) 1) 4 hf) 1
  apply Bool.eq_false_iff.mpr
  intro yes
  have small : price 7 0 0 0 (4*(2^17 * 128)) ≤ price f q e p t := by
    unfold price risk
    gcongr <;> exact Nat.zero_le _
  have no := (exactTest ..).mpr (small.trans ((exactTest ..).mp yes))
  rw [miss] at no
  contradiction

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedScore
