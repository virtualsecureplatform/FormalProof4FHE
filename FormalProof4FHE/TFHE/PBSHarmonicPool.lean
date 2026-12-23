module
public import FormalProof4FHE.TFHE.PBSHarmonicAdaptive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

def holds (A : Finset (Tuple n)) :=
  ∀ y, P y → residual (requests (R y)) ⊆ A

variable {A : Finset (Tuple n)}

theorem local_le (h : Prior R) (ha : holds R P A) :
    |Offset.localSum s x i R S U V P| ≤ weight A := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,local_exact]
  refine (norm_sum_le _ _).trans ?_
  have he (y) (hy : y ∈ Finset.univ.filter P) :
      ‖∑ k ∈ residual (requests (R y)), part s x i R S U V k y‖ ≤
      ∑ k ∈ A, ‖part s x i R S U V k y‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (ha y (Finset.mem_filter.mp hy).2) (fun _ _ _ => norm_nonneg _))
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => norm_nonneg _)).trans (sum_part s x i R S U V h k)

theorem effect_le (h : Prior R) (ha : holds R P A) :
    |Offset.effect s x i R P| ≤ weight A := by
  have hu : (𝔼 U, 𝔼 V, |Offset.localSum s x i R (Offset.cut i.val) U V P|) ≤ weight A :=
    Finset.expect_le Finset.univ_nonempty fun _ _ =>
      Finset.expect_le Finset.univ_nonempty fun _ _ => local_le s x i R _ _ _ P h ha
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    simp only [Offset.effect,←Finset.expect_neg_distrib]
    refine le_trans ?_ hu
    exact Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => neg_le_abs _
  · refine le_trans ?_ hu
    exact Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => le_abs_self _

theorem compare (h : Prior R) (ha : holds R P A) :
    |(𝔼 W, flag (P (ColumnLaw.rotation s x R W))) -
      (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z)))| ≤
    630 * weight A := by
  rw [Offset.identity s x R P h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => effect_le s x i R P h ha).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  rw [show stock.n = 630 from rfl]
  norm_num
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
