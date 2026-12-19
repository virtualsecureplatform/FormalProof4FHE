module
public import FormalProof4FHE.TFHE.PBSSlopeRare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {β : Type} [Fintype β] (G : Cell → RingTape → β → Space)
  (t : ℕ) (R : RingTape)

def image (P : Space → Prop) (v : Space) :=
  ∃ y e, P y ∧ y+widen e = v

theorem control (P : Space → Prop) (y : Space) :
    flag (¬heavy G t R y ∧ P y) ≤
      2 * 𝔼 e, flag (¬spike G t R (y+widen e) ∧ image P (y+widen e)) := by
  by_cases h : ¬heavy G t R y ∧ P y
  · rw [flag_true h]
    have hp := lt_of_not_ge h.1
    have he : 1 ≤ 𝔼 e, (flag (spike G t R (y+widen e)) +
        flag (¬spike G t R (y+widen e) ∧ image P (y+widen e))) := by
      apply Finset.le_expect Finset.univ_nonempty
      intro e _
      have q : image P (y+widen e) := ⟨y,e,h.2,rfl⟩
      by_cases g : spike G t R (y+widen e) <;> simp [g,q]
    rw [Finset.expect_add_distrib] at he
    linarith only [hp,he]
  rw [flag_false h]
  exact mul_nonneg (by norm_num) (Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem truncate (P : Space → Prop) :
    (∑ i, 𝔼 y, flag (¬heavy G t R (G i R y) ∧ P (G i R y))) ≤
      2^(t+1) * (𝔼 v, flag (image P v)) := by
  refine (Finset.sum_le_sum fun i _ =>
    Finset.expect_le_expect fun y _ => control G t R P (G i R y)).trans ?_
  simp only [←Finset.mul_expect,←Finset.mul_sum]
  rw [integrate G R (fun v => flag (¬spike G t R v ∧ image P v)),pow_succ' (2:ℝ) t,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ => ?_
  by_cases h : spike G t R v
  · rw [flag_false (show ¬(¬spike G t R v ∧ image P v) from fun hp => hp.1 h),mul_zero]
    exact mul_nonneg (by positivity) (flag_nonneg _)
  simp only [h,not_false_eq_true,true_and]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (flag_nonneg _)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
