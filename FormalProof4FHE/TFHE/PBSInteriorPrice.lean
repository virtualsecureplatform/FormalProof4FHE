module
public import FormalProof4FHE.TFHE.PBSInteriorUnroll
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
theorem paid (k : Secret) (d : ℕ) : Address.price d k ≤ 2^33 * Address.bill d := by
  have hl : (lowWeight k.1:ℝ) ≤ 630 := by
    exact_mod_cast (show lowWeight k.1 ≤ 630 from (all_keys (secret k)).low)
  have hr : (ternaryWeight k.2:ℝ) ≤ 394 := by
    suffices ternaryWeight k.2 ≤ 394 by exact_mod_cast this
    unfold ternaryWeight
    refine (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => ?_)).trans ?_
    · have := (k.2 i).isLt
      omega
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    exact le_rfl
  have hx : 2^33 = Real.exp (33 * Real.log 2) := by
    rw [show (33:ℝ) = ((33:ℕ):ℝ) by norm_num, Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [Address.price,Address.bill,hx,add_mul,one_mul,mul_add,two_mul,mul_add]
  simp only [←Real.exp_add]
  apply add_le_add <;> apply Real.exp_le_exp.mpr <;>
    unfold Address.right suffixDeviation Address.slack₁ Address.slack₂
  · linarith only [hr,Real.log_two_gt_d9]
  unfold Address.left lowDeviation
  linarith only [hr,hl,Real.log_two_gt_d9]
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
