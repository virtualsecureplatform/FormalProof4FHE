module
public import FormalProof4FHE.TFHE.PBSMixedCountPoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
/-- A weight in an interpolation between the mass and variation bounds. -/
abbrev Weight := Set.Icc (0:ℝ) 1
variable {n : ℕ}
open scoped Classical
variable (w : Weight)
variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
variable (r : Cipher × Vector) (z : ColumnLaw.Cell)
local notation "F" => ColumnLaw.see s x i r

def charge :=
  (1-w.val) * (𝔼 a, flag (F a = z)) +
  w.val * (1/2048) * flag (z ∈ Finset.univ.image F)

theorem positive : 0 ≤ charge w s x i r z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr w.property.2)
    (Finset.expect_nonneg fun _ _ => flag_nonneg _))
    (mul_nonneg (mul_nonneg w.property.1 (by norm_num)) (flag_nonneg _))

theorem total : (∑ z, charge w s x i r z) ≤ 1+w.val := by
  have hc : ((Finset.univ.image F).card:ℝ) ≤ 4096 := by
    exact_mod_cast SliceCell.count s (Response.lowPhase s x r.1 0) r.2 i
  have he : ∀ a, (∑ z, flag (F a = z)) = 1 := by
    intro a
    rw [Finset.sum_eq_single (F a),flag_true rfl]
    · exact fun y _ h => flag_false (Ne.symm h)
    simp
  have hm : (∑ z, flag (z ∈ Finset.univ.image F)) = ((Finset.univ.image F).card:ℝ) :=
    Quarter.members _
  simp only [charge,Finset.sum_add_distrib,← Finset.mul_sum,←Finset.expect_sum_comm,
    he,Fintype.expect_const,hm]
  linarith only [mul_le_mul_of_nonneg_left hc w.property.1]
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
