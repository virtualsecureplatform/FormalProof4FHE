module
public import FormalProof4FHE.TFHE.PBSTentJitter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
def distanceMean (z : ℤ) := 𝔼 i, 𝔼 j, ((z+jitter i j).natAbs:ℝ)
def bonus (z : ℤ) := 𝔼 i, 𝔼 j, (tri 22272 (z+jitter i j):ℝ)

theorem convex (z : ℤ) (hz : 0 ≤ z) (hu : z ≤ 22272) (i j : Jitter) :
    22272 * ((z + jitter i j).natAbs:ℝ) ≤
      (22272 - (z:ℝ)) * ((jitter i j).natAbs:ℝ) + (z:ℝ)*(22272 + (jitter i j:ℝ)) := by
  let a := jitter i j
  have ha : -22272 ≤ a := by unfold a jitter;omega
  have hr : 22272 * |z+a| ≤ (22272-z)*|a| + z*(22272+a) := by
    rcases le_total 0 (z+a) with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_abs_self a))]
    rw [abs_of_nonpos h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (neg_le_abs a)),
      mul_nonneg hz (show 0 ≤ 22272+a by omega)]
  simp only [←Int.natCast_natAbs] at hr
  have he := (Int.cast_le (R := ℝ)).mpr hr
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Int.cast_add] at he
  exact he

theorem close (z : ℤ) (hz : 0 ≤ z) (hu : z ≤ 22272) :
    3 * distanceMean z ≤ 22272 + 2*(z:ℝ) := by
  have hh := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    Finset.expect_le_expect (s := Finset.univ) fun j _ => convex z hz hu i j
  simp only [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const,zero,add_zero] at hh
  have he := mul_le_mul_of_nonneg_left width
    (show 0 ≤ 22272-(z:ℝ) from sub_nonneg.mpr (by exact_mod_cast hu))
  unfold distanceMean
  linarith only [he,hh]

theorem pay_pos (z : ℤ) (hz : 0 ≤ z) :
    2*distanceMean z ≤ 2*(z:ℝ) + bonus z := by
  by_cases hu : z ≤ 22272
  · have he : 22272 ≤ distanceMean z + bonus z := by
      unfold distanceMean bonus
      simp only [←Finset.expect_add_distrib]
      apply Finset.le_expect Finset.univ_nonempty
      intro i _
      apply Finset.le_expect Finset.univ_nonempty
      intro j _
      exact_mod_cast (show 22272 ≤ (z+jitter i j).natAbs + tri 22272 (z+jitter i j) by
        unfold tri;omega)
    linarith only [he,close z hz hu]
  have he (i j : Jitter) : ((z+jitter i j).natAbs:ℝ) = z + (jitter i j:ℝ) := by
    have h : ((z+jitter i j).natAbs:ℤ) = z+jitter i j := by unfold jitter;omega
    rw [←Int.cast_natCast,h,Int.cast_add]
  have hh : distanceMean z = z := by
    simp only [distanceMean,he,Finset.expect_add_distrib,Fintype.expect_const,zero,add_zero]
  rw [hh]
  exact le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _)

theorem pay (z : ℤ) :
    2*distanceMean z ≤ 2*(z.natAbs:ℝ) + bonus z := by
  rcases le_total 0 z with hz|hz
  · rw [show (z.natAbs:ℝ) = z by rw [←Int.cast_natCast,show (z.natAbs:ℤ) = z by omega]]
    exact pay_pos z hz
  have he : distanceMean z = distanceMean (-z) := by
    unfold distanceMean
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      congrArg Nat.cast (by unfold jitter;omega)
  have hh : bonus z = bonus (-z) := by
    unfold bonus
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      congrArg Nat.cast (by unfold tri jitter;omega)
  rw [he,hh,show (z.natAbs:ℝ) = ((-z:ℤ):ℝ) by rw [←Int.cast_natCast,show (z.natAbs:ℤ) = -z by omega]]
  exact pay_pos (-z) (by omega)
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
