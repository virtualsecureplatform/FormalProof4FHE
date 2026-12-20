module
public import FormalProof4FHE.TFHE.PBSTwoWeightsTree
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
open Quarter (amount column signed)
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

def bounded (a : ℝ) := ∀ y, P y → price w (A (R y)) ≤ a

theorem amount_le (h : Prior R) {a : ℝ} (ha : 0 ≤ a) (hb : bounded w R P A a) :
    ‖amount s x i R S U V P A‖ ≤ a * (1+w.val)^n := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ y ∈ Finset.univ.filter P, a * bill w s x i R S U V y) ?_ ?_
  · refine Finset.sum_le_sum fun y hy => (norm_sum_le _ _).trans ?_
    have ht := mul_le_mul_of_nonneg_right (hb y (Finset.mem_filter.mp hy).2)
      (bill_nonneg w s x i R S U V y)
    unfold price at ht
    rw [Finset.sum_mul] at ht
    exact (Finset.sum_le_sum fun k _ => mode_le w s x i R S U V k y).trans ht
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => bill_nonneg w _ _ _ _ _ _ _ _)).trans
      (sum_bill w _ _ _ _ _ _ _ h)) ha
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
