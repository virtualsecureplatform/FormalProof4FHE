module
public import FormalProof4FHE.TFHE.PBSQuarterStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

def heavy (cs : Fin n → Cipher) := 1/2^1000 < price (remainder paid cs)

theorem some_remaining (cs : Fin n → Cipher) (h : heavy cs) :
    (remainder paid cs).Nonempty := by
  by_contra! he
  norm_num [heavy,he,price] at h

theorem light (h : Prior R) (hn : n ≤ 5517) (hb : ∀ y, P y → ¬heavy (R y)) :
    |signed s x R P (remainder paid)| ≤ 1/2^52 := by
  refine (signed_le s x R P _ h (a := 1/2^1000) (by positivity)
    (fun y hy => le_of_not_gt (hb y hy))).trans ?_
  have ht : (9/8:ℝ)^n ≤ 2^938 := (pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity :
    (0:ℝ) ≤ 1/2^1000)) (by norm_num : (0:ℝ) ≤ 630)).trans (by norm_num)

theorem neglect (h : Prior R) (hn : n ≤ 5517) (hg : ∀ y, P y → good (R y))
    (hb : ∀ y, P y → ¬heavy (R y)) :
    (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z))) ≤
      (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) + 1/2^46 := by
  linarith only [compare s x R P h hn hg,(abs_le.mp (light s x R P h hn hb)).1]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
