module
public import FormalProof4FHE.TFHE.PBSTwoWeightsRecords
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

theorem column_le (h : Prior R) {a : ℝ} (ha : 0 ≤ a) (hb : bounded w R P A a) :
    |Quarter.column s x i R P A| ≤ a * (1+w.val)^n := by
  have hi (U V) : |(amount s x i R (Offset.cut i.val) U V P A).re| ≤ a * (1+w.val)^n :=
    (Complex.abs_re_le_norm _).trans (amount_le w s x i R _ U V P A h ha hb)
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [neg_le,Quarter.column,←Finset.expect_neg_distrib]
    refine Finset.expect_le Finset.univ_nonempty fun U _ => ?_
    rw [←Finset.expect_neg_distrib]
    exact Finset.expect_le Finset.univ_nonempty fun V _ => (neg_le_abs _).trans (hi U V)
  exact Finset.expect_le Finset.univ_nonempty fun U _ =>
    Finset.expect_le Finset.univ_nonempty fun V _ => (le_abs_self _).trans (hi U V)

theorem signed_le (h : Prior R) {a : ℝ} (ha : 0 ≤ a) (hb : bounded w R P A a) :
    |Quarter.signed s x R P A| ≤ 630 * (a * (1+w.val)^n) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => column_le w s x j R P A h ha hb).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  rfl
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
