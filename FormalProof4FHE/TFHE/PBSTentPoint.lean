module
public import FormalProof4FHE.TFHE.PBSTentMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (Delta height)

def shift (x : Word) (i : Jitter) : Word :=
  x + ⟨i.val,by omega⟩

def mean (x y : Word) := 𝔼 i, 𝔼 j, word (shift x i) (shift y j)

theorem shift_cost (x y : Word) (d : Delta) (z : ℤ)
    (hz : (y.val:ℤ) - x.val ≡ z + d.val*262144 [ZMOD 2^32]) (i j : Jitter) :
    cost (((shift y j).val:ℤ) - (shift x i).val) = cost (z+jitter i j+d.val*262144) := by
  apply cost_mod
  rw [add_right_comm z (jitter i j)]
  refine Int.ModEq.trans ?_ (hz.add_right (jitter i j))
  norm_num [Int.ModEq,shift,Fin.val_add,jitter]
  omega

theorem paid (d : Delta) (z : ℤ) (hz : -284416 ≤ z ∧ z ≤ 284416) :
    (height 6 d.val:ℝ) * (2*(284416-z.natAbs)) ≤
      𝔼 i, 𝔼 j, (cost (z+jitter i j+d.val*262144):ℝ) := by
  have he (i j : Jitter) : (height 6 d.val:ℝ) *
      (2*(284416-(z+jitter i j).natAbs) + tri 22272 (z+jitter i j)) ≤
        cost (z+jitter i j+d.val*262144) := by
    have hh := (Int.cast_le (R := ℝ)).mpr (covered d (z+jitter i j) (by unfold jitter;omega))
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Int.cast_add] at hh
    exact hh
  refine le_trans ?_ (Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ => he i j)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Fintype.expect_const]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := pay z
  unfold distanceMean bonus at hh
  linarith only [hh]

theorem payment (x y : Word) (d : Delta) (z : ℤ)
    (he : (y.val:ℤ) - x.val ≡ z + d.val*262144 [ZMOD 2^32])
    (hz : z.natAbs ≤ 284416) :
    (height 6 d.val:ℝ) * ((284416-z.natAbs:ℝ) / 4294967296) ≤ mean x y := by
  unfold mean word
  simp only [shift_cost x y d z he,←Finset.expect_div]
  linarith only [paid d z (by omega)]

theorem mean_nonneg (x y : Word) : 0 ≤ mean x y := by
  unfold mean word
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by positivity
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
