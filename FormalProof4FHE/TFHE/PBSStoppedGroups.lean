module
public import FormalProof4FHE.TFHE.PBSStoppedReplay
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
variable {X Y : Type} [Fintype X] (a : X → Y)
open Classical in
def groups : Finset Y := Finset.univ.image a

theorem belongs (x : X) : a x ∈ groups a := by
  classical
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem partition (p : Y → ℝ) (f : X → ℝ) :
    (𝔼 x, p (a x) * f x) =
      ∑ y ∈ groups a, p y * 𝔼 x, flag (a x = y) * f x := by
  classical
  simp only [Finset.mul_expect,← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (a x) (belongs a x)]
  · rw [flag_true rfl,one_mul]
  intro y _ h
  rw [flag_false (Ne.symm h),zero_mul,mul_zero]

theorem diagonal {Z : Type} [Fintype Z] (b : X → Z) (f : Z → X → ℝ) :
    (𝔼 x, f (b x) x) = ∑ z, 𝔼 x, flag (b x = z) * f z x := by
  classical
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (b x) (Finset.mem_univ _)]
  · rw [flag_true rfl,one_mul]
  intro y _ h
  rw [flag_false (Ne.symm h),zero_mul]

def diff (b : X → Prop) (y : Y) :=
  (𝔼 x, flag (a x = y) * flag (b x)) -
  (𝔼 x, flag (a x = y)) * (𝔼 x, flag (b x))

theorem covariance (p : Y → ℝ) (b : X → Prop) :
    (𝔼 x, flag (b x) * (p (a x) - 𝔼 u, p (a u))) =
      ∑ y ∈ groups a, p y * diff a b y := by
  rw [show (fun x => flag (b x) * (p (a x) - 𝔼 u, p (a u))) =
    fun x => p (a x) * flag (b x) - (𝔼 u, p (a u)) * flag (b x) from
      funext fun x => by ring,Finset.expect_sub_distrib,partition,← Finset.mul_expect]
  have he := partition a p (fun _ => 1)
  simp only [mul_one] at he
  rw [he,Finset.sum_mul,←Finset.sum_sub_distrib]
  simp only [diff,mul_sub,mul_assoc]
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
