module
public import FormalProof4FHE.TFHE.PBSQuarterCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
variable (r : Cipher × Vector) (z : ColumnLaw.Cell)
local notation "F" => ColumnLaw.see s x i r

def charge :=
  (7/8) * (𝔼 a, flag (F a = z)) +
  (1/8) * (1/2048) * flag (z ∈ Finset.univ.image F)

theorem positive : 0 ≤ charge s x i r z :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.expect_nonneg fun _ _ => flag_nonneg _))
    (mul_nonneg (by norm_num) (flag_nonneg _))

theorem members {α : Type} [Fintype α] (A : Finset α) :
    (∑ z, flag (z ∈ A)) = (A.card:ℝ) := by
  rw [←Finset.sum_subset (Finset.subset_univ A) (fun _ _ hn => flag_false hn)]
  exact (Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ hz => flag_true hz)).trans (by simp)

theorem total : (∑ z, charge s x i r z) ≤ 9/8 := by
  have hc : ((Finset.univ.image F).card:ℝ) ≤ 4096 := by
    exact_mod_cast SliceCell.count s (Response.lowPhase s x r.1 0) r.2 i
  have he : ∀ a, (∑ z, flag (F a = z)) = 1 := by
    intro a
    rw [Finset.sum_eq_single (F a),flag_true rfl]
    · exact fun y _ h => flag_false (Ne.symm h)
    simp
  have hm : (∑ z, flag (z ∈ Finset.univ.image F)) = ((Finset.univ.image F).card:ℝ) :=
    members _
  simp only [charge,Finset.sum_add_distrib,← Finset.mul_sum,←Finset.expect_sum_comm,
    he,Fintype.expect_const,hm]
  linarith only [hc]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
