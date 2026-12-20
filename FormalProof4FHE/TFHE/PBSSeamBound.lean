module
public import FormalProof4FHE.TFHE.PBSSeamBins
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) (p : Z)
local notation "Cell" => Fin 2048
local notation "Y" => Fin 2048 × Merge.Off

theorem atom (y : Y) :
    (𝔼 u, flag (frame s p u = y)) ≤ (1/8) / Fintype.card Merge.Off :=
  (point s p y).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem finite (F : Y → ℝ) (hf : ∀ y, 0 ≤ F y) :
    (𝔼 u, F (frame s p u)) ≤ (1/8) * ∑ i : Cell, 𝔼 a, F (i,a) := by
  have he (u) : F (frame s p u) =
      ∑ y, flag (frame s p u = y) * F y := by
    classical
    symm
    rw [Finset.sum_eq_single (frame s p u)]
    · rw [flag_true rfl,one_mul]
    · intro y _ h
      rw [flag_false (Ne.symm h),zero_mul]
    simp
  simp only [he,Finset.expect_sum_comm,←Finset.expect_mul]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (atom s p y) (hf y)).trans_eq ?_
  rw [←Finset.mul_sum,Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card,←Finset.sum_div]
  ring

def pick (a : Merge.Off) : Vector := (expand s).symm (a,fun _ => 0)

theorem bins_pick (a) : bins (pick s a) = a :=
  congrArg Prod.fst ((expand s).apply_symm_apply (a,fun _ => 0))
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
