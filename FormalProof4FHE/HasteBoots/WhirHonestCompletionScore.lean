module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarCount

@[expose] public section
/-! An integer comparison equivalent to the combined upper bound on completion failure. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletionScore
open WhirHonestScalarCount (base missing exactLoss tally)
open WhirHonestScalarLoss (loss)
open WhirHonestRetryRisk (risk)
open WhirParameters (goldExt4Size)
noncomputable section

variable (f q e p t d : ℕ)

def price :=
  (risk q 1 e + (q : ENNReal) * loss f) +
    (((p : ENNReal) * loss f + p * (1 / goldExt4Size)) +
    (d * ((t : ENNReal) * loss f) + 15 / 2^133))

def score :=
  ((q*e + p)*base^f + (q + p + d*t)*missing f*goldExt4Size)*2^133

def scale := goldExt4Size * base^f

def fits := decide (score f q e p t d ≤ 17 * scale f)

private theorem scaled :
    price f q e p t d * ((scale f : ENNReal) * 2^133) =
      (score f q e p t d : ENNReal) + 15 * scale f := by
  have pos : 0 < goldExt4Size := by decide +kernel
  have inv : (1 / (goldExt4Size : ENNReal)) * goldExt4Size = 1 :=
    ENNReal.div_mul_cancel (by positivity) (by finiteness)
  have nonce : (15 / 2^133 : ENNReal) * 2^133 = 15 :=
    ENNReal.div_mul_cancel (by positivity) (by finiteness)
  unfold price score risk scale
  rw [show (e : ENNReal) / goldExt4Size = e * (1 / (goldExt4Size : ENNReal)) by
    rw [← mul_div_assoc,mul_one],tally]
  push_cast
  calc
    _ = (((q*e + p : ENNReal)*((1 / goldExt4Size)*goldExt4Size)*(base : ENNReal)^f +
           (q + p + d*t : ENNReal)*(loss f * (base : ENNReal)^f)*goldExt4Size)*2^133 +
           (15 / 2^133 * 2^133)*(goldExt4Size * (base : ENNReal)^f)) := by ring
    _ = _ := by rw [inv,nonce,exactLoss,mul_one]; norm_num

theorem exactTest : fits f q e p t d = true ↔ price f q e p t d ≤ 1 / 2^128 := by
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
  exact (show ∀ x y : ℕ, x ≤ 17 * y ↔
    (x : ENNReal) + 15*y ≤ 32*y from by
      intro x y
      norm_cast
      omega) _ _

theorem extendsPrevious (hf : 9 ≤ f) (he : q * e ≤ 2^127) (hq : q ≤ t)
    (hp : p ≤ t) (ht : t ≤ 2^47) (hd : d ≤ 4) : fits f q e p t d = true :=
  (exactTest ..).mpr (WhirHonestCompletionPrice.numeric f q e p t d hf he hq hp ht hd)

theorem larger : fits 9 (2^48) (2^79 + 1) (2^48 + 2^20) (2^48 + 2^30) 4 = true := by
  decide +kernel

theorem eightTooShort (hf : f ≤ 8) (ht : 4*(2^17 * 267) ≤ t) (hd : 1 ≤ d) :
    fits f q e p t d = false := by
  have miss : fits 8 0 0 0 (4*(2^17 * 267)) 1 = false := by decide +kernel
  have mono : loss 8 ≤ loss f := by
    unfold loss
    exact tsub_le_tsub_left (BudgetedUniformSequence.completion_monotone _ _
      (CanonicalCoefficientVector.scalar_law NativeFields.goldilocksModulus
        (by decide +kernel) 1) 4 hf) 1
  apply Bool.eq_false_iff.mpr
  intro yes
  have small : price 8 0 0 0 (4*(2^17 * 267)) 1 ≤ price f q e p t d := by
    unfold price risk
    gcongr <;> exact Nat.zero_le _
  have no := (exactTest ..).mpr (small.trans ((exactTest ..).mp yes))
  rw [miss] at no
  contradiction

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletionScore
