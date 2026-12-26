module
public import FormalProof4FHE.TFHE.PBSLevelSixRefine
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open ShuffleSum (mix forces cap fibres disp unitMass group)
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {r M : ℕ} (V W : Fin r → B → A) (z u : A)

theorem side (hw : fibres W M) (p : (Fin r → B) → ℝ) (hp : unitMass p) :
    ∑ a, ∑ b, p a ^ 2 * flag (z + disp V a + disp W b = u) ≤ (M:ℝ) := by
  simp_rw [←Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (ShuffleSum.cap W hw (z+disp V a) u) (sq_nonneg _)).trans ?_
  rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg M)).trans_eq (one_mul _)

theorem pair (hv : fibres V M) (hw : fibres W M)
    (p q : (Fin r → B) → ℝ) (hp : unitMass p) (hq : unitMass q) :
    ShuffleSum.mix (disp V) p (ShuffleSum.mix (disp W) q (fun a => flag (a = u))) z ≤ (M:ℝ) := by
  have ht (a b : Fin r → B) :
      2 * (p a * (q b * flag (z + disp V a + disp W b = u))) ≤
        p a^2 * flag (z + disp V a + disp W b = u) +
        q b^2 * flag (z + disp W b + disp V a = u) := by
    rw [add_right_comm z (disp V a)]
    nlinarith only [mul_nonneg (sq_nonneg (p a - q b))
      (flag_nonneg (z+disp W b+disp V a = u))]
  rw [←mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
  simp only [ShuffleSum.mix,Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ht a b).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => q b^2 * flag (z + disp W b + disp V a = u)),two_mul]
  exact add_le_add (side V W _ _ hw p hp) (side W V _ _ hv q hq)

theorem force_pair (hv : fibres V M) (hw : fibres W M) :
    forces (List.ofFn V ++ List.ofFn W) (fun a => flag (a = u)) M := by
  apply group
  intro p hp
  rw [← List.append_nil (List.ofFn W)]
  apply group
  intro q hq
  exact fun z => pair W V z u hw hv q p hq hp
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
