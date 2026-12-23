module
public import FormalProof4FHE.TFHE.PBSCompensatedFourth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def q : ℝ := 2/5
def cost : ℝ := 1417/10000

theorem average :
    (𝔼 x, Real.exp (q * powerOf x)) ≤ Real.exp cost := by
  have hx (x : Word) : Real.exp (q * powerOf x) ≤
      1 + q * powerOf x + (59/100*q^2)*(powerOf x)^2 := by
    obtain ⟨hl,hu⟩ := Spectral.power_range x
    have hq : 0 ≤ q := by norm_num [q]
    refine (exp_bound _ (mul_nonneg hq hl)
      (mul_le_of_le_one_right hq hu)).trans_eq ?_
    ring
  refine (Finset.expect_le_expect fun x _ => hx x).trans ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ cost by norm_num [cost]) 5
  norm_num [Finset.sum_range_succ,Nat.factorial,cost] at he
  unfold q cost
  linarith only [Spectral.power_mean,fourth,he]

def term (z : ℤ) (x : Word) :=
  q * ((Fourier.signed ((x.val:ℤ) + z):ℝ)^2/2^62)

theorem mean (z : ℤ) :
    (𝔼 x, Real.exp (term z x)) ≤ Real.exp cost := by
  have he (x) : term z x = q * powerOf (addWord (z+2^31) x) := by
    have h := Spectral.translated z x
    unfold Spectral.term at h
    unfold term
    rw [show (Fourier.signed ((x.val:ℤ) + z):ℝ)^2/2^62 = _ from
      (div_left_inj' (show (32:ℝ) ≠ 0 by norm_num)).mp h]
  rw [Fintype.expect_equiv (addWord (z+2^31)) _ (fun x => Real.exp (q * powerOf x))
    (fun x => by rw [he])]
  exact average
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
