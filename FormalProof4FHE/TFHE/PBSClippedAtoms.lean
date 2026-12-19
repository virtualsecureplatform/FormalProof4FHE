module
public import FormalProof4FHE.TFHE.PBSOverflowArbitrary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
open scoped Classical
variable {x y a b : ℝ}

/-- Discard excess from each marginal once. For an event depending
only on one side, keep the full original mass of the other side. -/
theorem atom (P Q J : Prop) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (@ite ℝ (P ∨ Q ∨ J) (Classical.propDecidable _) (x*y) 0) ≤
      max (x-a) 0 * y + x * max (y-b) 0 +
        (a * flag P * y + b * flag Q * x + a*b * flag J) := by
  have h1 : x*y ≤ max (x-a) 0 * y + min x a * y := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by cases le_total x a <;> grind) hy
  have h2 : min x a * y ≤ x * max (y-b) 0 + min x a * min y b := by
    refine le_trans (b := min x a * max (y-b) 0 + min x a * min y b) ?_ ?_
    · rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (by cases le_total y b <;> grind) (le_min hx ha)
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_max_right _ _)) le_rfl
  have he := h1.trans (add_le_add le_rfl h2)
  rw [←add_assoc] at he
  have hp := flag_nonneg P
  have hq := flag_nonneg Q
  have hj := flag_nonneg J
  split
  · rename_i e
    refine he.trans (add_le_add le_rfl ?_)
    rcases e with u|u|u
    · rw [flag_true u,mul_one]
      exact (mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hy hb) ha).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [flag_true u,mul_one,mul_comm b x]
      exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hy hb) hx).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    rw [flag_true u,mul_one]
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hy hb) ha).trans
      (le_add_of_nonneg_left (by positivity))
  positivity
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
