module
public import FormalProof4FHE.TFHE.PBSMirrorCones
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Engine

/-- The rounded product contributes only on the newly inserted row.
The existing partial sum sees a single rounded addition. -/
theorem insert_error (f : Arithmetic) (v x y : ℂ) :
    ‖f.pair (v + f.cmul x y) - (v + x*y)‖ ≤ u*‖v‖ + (5*u)*(‖x‖*‖y‖) := by
  have he := f.cmul_error x y
  have hp : ‖f.cmul x y‖ ≤ (1+3*u) * (‖x‖*‖y‖) := by
    refine (norm_le_norm_sub_add _ (x*y)).trans ?_
    rw [norm_mul x]
    exact (add_le_add he le_rfl).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v + f.cmul x y) _).trans ?_
  rw [add_sub_add_left_eq_sub]
  have hv := (norm_add_le v (f.cmul x y)).trans (add_le_add le_rfl hp)
  refine (add_le_add ((f.pair_error _).trans (mul_le_mul_of_nonneg_left hv u_pos.le)) he).trans ?_
  rw [mul_add,add_assoc,← mul_assoc,← add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num [u]) (by positivity))

def dotRate (n : ℕ) : ℝ := (1+u)^n*(1+5*u)-1

theorem dot_floor (n : ℕ) : 5*u ≤ dotRate n := by
  have h := one_le_pow₀ (show 1 ≤ 1+u by linarith [u_pos]) (n := n)
  unfold dotRate
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1+5*u by linarith [u_pos])]

variable {ι : Type*} (f : Arithmetic) (x y : ι → ℂ)

theorem step_error (i : ι) (l : List ι) :
    ‖f.dot x y (i::l) - (f.dot x y l + x i*y i)‖ ≤
      u * ‖f.dot x y l‖ + (5*u) * (‖x i‖ * ‖y i‖) := by
  cases l with
  | nil =>
    simp only [dot,List.isEmpty_nil,ite_true,norm_zero,zero_add,mul_zero]
    exact (f.cmul_error _ _).trans (mul_le_mul_of_nonneg_right (by norm_num [u]) (by positivity))
  | cons a l =>
    rw [dot, List.isEmpty_cons, ite_eq_right (by decide : ¬false = true)]
    exact insert_error _ _ _ _
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
