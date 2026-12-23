module
public import FormalProof4FHE.TFHE.PBSShuffleSumGroup
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {r : ℕ} (V : Fin r → B → A) (f : A → ℝ) (D : ℝ)

variable {M : ℕ} (hm : fibres V M) (z u : A)
local notation "hit(" x ", " y ")" => flag (z + disp V x + disp V y = u)

include hm in
theorem side (p : (Fin r → B) → ℝ) (hp : unitMass p) :
    ∑ a, ∑ b, p a ^ 2 * hit(a, b) ≤ (M:ℝ) := by
  simp_rw [←Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (cap V hm (z+disp V a) u) (sq_nonneg (p a))).trans ?_
  rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg M)).trans_eq (one_mul _)

include hm in
theorem doubled (p q : (Fin r → B) → ℝ) (hp : unitMass p) (hq : unitMass q) :
    mix (disp V) p (mix (disp V) q (fun a => flag (a = u))) z ≤ (M:ℝ) := by
  have ht (a b : Fin r → B) :
      2 * (p a * (q b * hit(a, b))) ≤ p a^2 * hit(a, b) + q b^2 * hit(b, a) := by
    rw [add_right_comm z (disp V b)]
    nlinarith only [mul_nonneg (sq_nonneg (p a - q b)) (flag_nonneg (z+disp V a+disp V b = u))]
  rw [←mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
  simp only [mix,Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ht a b).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => q b^2 * hit(b, a)),two_mul]
  exact add_le_add (side V hm z u p hp) (side V hm z u q hq)

include hm in
theorem force_pair :
    forces (List.ofFn V ++ List.ofFn V) (fun a => flag (a = u)) M := by
  apply group
  intro p hp
  rw [← List.append_nil (List.ofFn V)]
  apply group
  intro q hq
  exact fun z => doubled V hm z u q p hq hp
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
