module
public import FormalProof4FHE.TFHE.PBSHybridSupport
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers)

def factor : ℝ := 2786

theorem product (g : Frame → ℝ) :
    (∑ y, Response.cap * g y) = factor * 𝔼 y, g y := by
  rw [←Finset.mul_sum,Response.cap,Fintype.expect_eq_sum_div_card,factor]
  ring

theorem average_point (o : Op) (g : Frame → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (𝔼 W, flag (keep t d k v f o W) * g (frame t k f o W)) ≤
      factor * 𝔼 y, g y := by
  by_cases h : active (query f o)
  · have he (W : SwitchMasks) :
        (∑ y, flag (frame t k f o W = y) * g y) = g (frame t k f o W) := by
      rw [Finset.sum_eq_single (frame t k f o W)]
      · rw [flag_true rfl,one_mul]
      · intro y _ hy;rw [flag_false (Ne.symm hy),zero_mul]
      simp
    refine (Finset.expect_le_expect fun W _ => le_trans
      (mul_le_of_le_one_left (hg _) ((monoFlag (b := True) fun _ => trivial).trans_eq
        (flag_true trivial))) (he W).symm.le).trans ?_
    rw [← product,Finset.expect_sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.expect_mul]
    exact mul_le_mul_of_nonneg_right (Response.atom t k (query f o) h y) (hg _)
  simp only [keep,accepts,h,false_and,flag_false not_false,zero_mul,Fintype.expect_const]
  exact mul_nonneg (by norm_num [factor]) (Finset.expect_nonneg fun _ _ => hg _)

theorem lift (o : Op) (p : Registers → ℝ) (hp : ∀ g, 0 ≤ p g) :
    advance t d k v f o p ≤ factor * 𝔼 y, p (next t k f y) :=
  average_point t d k v f o (fun y => p (next t k f y)) (fun _ => hp _)
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
