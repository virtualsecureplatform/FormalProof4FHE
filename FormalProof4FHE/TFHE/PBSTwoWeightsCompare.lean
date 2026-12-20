module
public import FormalProof4FHE.TFHE.PBSTwoWeightsBoth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable (w : Weight)
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

theorem total_cost (n : ℕ) : 630 * (17 * allowance w n * (1+w.val)^n) ≤ 10710/2^63 := by
  have he := positive_base w
  rw [allowance]
  field_simp
  norm_num

theorem first_cost (n : ℕ) :
    630 * (18 * RelationBands.threshold n * (9/8)^n) ≤ 11340/2^61 := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (RelationBands.ceiling n)
    (by unfold RelationBands.threshold;positivity : (0:ℝ) ≤ 18 * RelationBands.threshold n))
    (by norm_num : (0:ℝ) ≤ 630)).trans ?_
  rw [RelationBands.threshold,RelationBands.pad,pow_add]
  field_simp
  norm_num

theorem compare (h : Prior R) (hb : ∀ y, P y → ¬heavy w (R y)) :
    (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z))) ≤
      (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) + 1/2^47 := by
  have ht : 0 ≤ RelationBands.threshold n := by unfold RelationBands.threshold; positivity
  have he := Quarter.identity s x R P (main w) h (subset w)
  have hv := (abs_le.mp (Quarter.signed_le s x R P (main w) h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 18) ht)
    (fun y hy => combined w _ (hb y hy)))).1
  have hu := (abs_le.mp (signed_le w s x R P (Quarter.remainder (main w)) h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) (allowance_pos w (n:=n)).le)
    (fun _ _ => complement w _))).1
  linarith only [he,hv,hu,first_cost n,total_cost w n]
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
