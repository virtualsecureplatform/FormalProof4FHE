import FormalProof4FHE.LWE.GSWOneCircularNativeBalanceMoment

/-! # Bounding the distance weight for groups of signs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBalance
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open NativeShort (ratio put split_sum)

/-! ## Controlling the distance weight with two exponential moments -/

section

theorem regular (n r D : ℕ) (hn : 0 < (n:ℝ)) (z : ℝ) (hz : (n:ℝ) - 2*r = z)
    (hl : z ≤ n/2) : ratio n r ^ D ≤ 1 + Real.exp (2*D/n*z) := by
  by_cases h : z ≤ 0
  · have hs : ratio n r ≤ 1 := by
      rw [ratio,div_le_iff₀ (by positivity)]
      linarith
    exact (pow_le_one₀ (by unfold ratio; positivity) hs).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hs : ratio n r ≤ 2*z/n + 1 := by
    rw [ratio,div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl (le_of_not_ge h),congrArg (· * z) hz]
  refine le_trans (pow_le_pow_left₀ (by unfold ratio; positivity)
    (hs.trans (Real.add_one_le_exp _)) D) ?_
  rw [← Real.exp_nat_mul,show D * (2*z/n) = 2*D/n*z by ring]
  exact le_add_of_nonneg_left zero_le_one

theorem weight (n r D : ℕ) (hn : 0 < (n:ℝ)) (z a : ℝ) (hz : (n:ℝ) - 2*r = z) (ha : 0 ≤ a) :
    ratio n r ^ D ≤ 1 + Real.exp (2*D/n*z) +
      Real.exp (D*Real.log (n+1)-a*n/2) * Real.exp (a*z) := by
  rcases le_total z (n/2) with hl|hl
  · exact (regular n r D hn z hz hl).trans (le_add_of_nonneg_right (by positivity))
  have hs : ratio n r ≤ (n:ℝ)+1 := by
    rw [ratio,div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (n:ℝ)*r by positivity]
  refine (pow_le_pow_left₀ (by unfold ratio; positivity) hs D).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  calc
    _ = Real.exp (D*Real.log (n+1)) := by rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hl ha]

end

/-! ## Mean distance weight for the parity encoding -/

section

theorem mean_bound (b d n D : ℕ) (r : (Fin b → Bits d) → ℕ)
    (hn : 0 < (n:ℝ)) (hr : ∀ u, (n:ℝ) - 2*r u = total u)
    (a C : ℝ) (ha : 0 ≤ a) (hp : 4*d*a ≤ 1)
    (ht : 4*d*(2*D/n:ℝ) ≤ 1) (hC : cost b d (2*D/n) ≤ C)
    (hs : D*Real.log (n+1) + cost b d a ≤ a*n/2) :
    (𝔼 u, ratio n (r u) ^ D) ≤ 2 + Real.exp C := by
  let t : ℝ := 2*D/n
  let v := D*Real.log (n+1)-a*n/2
  calc
    _ ≤ 𝔼 u, (1 + Real.exp (t*total u) + Real.exp v * Real.exp (a*total u)) :=
      Finset.expect_le_expect fun u _ ↦ weight n (r u) D hn _ a (hr u) ha
    _ ≤ 1 + Real.exp C + Real.exp v * Real.exp (cost b d a) := by
      rw [Finset.expect_add_distrib,Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect]
      refine add_le_add (add_le_add le_rfl ?_) ?_
      · exact (total_exp b d t (by unfold t; positivity) ht).trans (Real.exp_le_exp.mpr hC)
      · exact mul_le_mul_of_nonneg_left (total_exp b d a ha hp) (Real.exp_pos _).le
    _ ≤ _ := by
      have h : Real.exp v * Real.exp (cost b d a) ≤ 1 := by
        rw [← Real.exp_add,Real.exp_le_one_iff]
        unfold v
        linarith
      linarith

end

/-! ## A uniform bound on the exponential cost -/

section

theorem main_cost {b d n D : ℕ} {C : ℝ}
    (hn : (n:ℝ) = b*(d+1:ℝ)^2) (hp : 0 < (n:ℝ))
    (hb : (b:ℝ) ≤ d+1) (hd : 8*(D:ℝ) ≤ b*(d+1:ℝ))
    (hs : (D:ℝ)^2 ≤ C*n) :
    4*d*(2*D/n:ℝ) ≤ 1 ∧ cost b d (2*D/n) ≤ 1+16*C := by
  have hu : 8*(D:ℝ)*(d+1) ≤ n := by
    rw [hn,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith [show 0 ≤ (D:ℝ) by positivity]
  · have hv : 4*(b:ℝ)*D ≤ n := by
      have he := mul_le_mul_of_nonneg_right hb (show 0 ≤ (D:ℝ) by positivity)
      linarith
    calc
      _ = (4*(b:ℝ)*D+16*D^2)/n := by
        unfold cost
        rw [mul_add,show (b:ℝ)*(4*(d+1)^2*(2*D/n)^2) = 4*n*(2*D/n)^2 by
          rw [hn]; ring]
        field_simp
        ring
      _ ≤ _ := by
        rw [div_le_iff₀ hp]
        linarith

theorem rare_cost {b d n D : ℕ}
    (hn : (n:ℝ) = b*(d+1:ℝ)^2) (hm : 16 ≤ (d+1:ℝ))
    (hd : 64*(D:ℝ)*Real.log (n+1) ≤ b*(d+1:ℝ)) :
    ∃ a : ℝ, 0 ≤ a ∧ 4*d*a ≤ 1 ∧ D*Real.log (n+1) + cost b d a ≤ a*n/2 := by
  refine ⟨1/(16*(d+1)),by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hc : cost b d (1/(16*(d+1))) ≤ b * (1/8 + (1/64:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    · field_simp
      ring
  rw [show (1:ℝ)/(16*(d+1))*n/2 = b*(d+1)/32 by rw [hn]; field_simp; ring]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (b:ℝ) by positivity)]

theorem bounded {b d n D : ℕ} {C : ℝ}
    (r : (Fin b → Bits d) → ℕ) (hr : ∀ u, (n:ℝ) - 2*r u = total u)
    (hn : (n:ℝ) = b*(d+1:ℝ)^2) (hp : 0 < (n:ℝ))
    (hb : (b:ℝ) ≤ d+1) (hm : 16 ≤ (d+1:ℝ))
    (hd : 64*D*(1+Real.log (n+1)) ≤ b*(d+1:ℝ))
    (hs : (D:ℝ)^2 ≤ C*n) :
    (𝔼 u, ratio n (r u)^D) ≤ 2 + Real.exp (1+16*C) := by
  have hu := mul_nonneg (show 0 ≤ (D:ℝ) by positivity)
    (Real.log_nonneg (show 1 ≤ (n+1:ℝ) by linarith))
  have hd' : 0 ≤ (D:ℝ) := by positivity
  obtain ⟨ht,hC⟩ := main_cost hn hp hb (by linarith) hs
  obtain ⟨a,ha,hl,hv⟩ := rare_cost (D := D) hn hm (by linarith)
  exact mean_bound b d n D r hp hr _ _ ha hl ht hC hv

end

/-! ## Accounting for unused positions in a layout -/

section

theorem pad_one {b d n q D : ℕ} (hq : (q:ℝ) = b*(d+1:ℝ)^2)
    (he : (n:ℝ)+1 ≤ b*(d+1+1:ℝ)^2) (r : ℕ) :
    ratio n r ^ D ≤ Real.exp (2*D/(d+1)) * ratio q r ^ D := by
  have h : ratio n r ≤ (1/(d+1:ℝ)+1)^2 * ratio q r := by
    rw [ratio,ratio,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine he.trans ?_
    rw [hq, mul_add _ _ 1]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_of_eq (by field_simp; ring)
  refine (pow_le_pow_left₀ (by unfold ratio; positivity) h D).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold ratio; positivity)
  have h' : 0 ≤ 1/(d+1:ℝ)+1 := by positivity
  refine (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ h' (Real.add_one_le_exp _) 2) D).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply le_of_eq
  push_cast
  congr 1
  ring

theorem padded {b d n q D : ℕ} {C : ℝ} (r : (Fin b → Bits d) → ℕ)
    (hr : ∀ u, (q:ℝ) - 2*r u = total u)
    (hq : (q:ℝ) = b*(d+1:ℝ)^2) (hp : 0 < (q:ℝ)) (he : (n:ℝ)+1 ≤ b*(d+1+1:ℝ)^2)
    (hb : (b:ℝ) ≤ d+1) (hm : 16 ≤ (d+1:ℝ))
    (hd : 64*D*(1+Real.log (q+1)) ≤ b*(d+1:ℝ))
    (hs : (D:ℝ)^2 ≤ C*q) :
    (𝔼 u, ratio n (r u)^D) ≤ Real.exp (2*D/(d+1)) * (2 + Real.exp (1+16*C)) := by
  refine (Finset.expect_le_expect (fun u _ ↦ pad_one (D := D) hq he (r u))).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (bounded r hr hq hp hb hm hd hs) (Real.exp_pos _).le

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBalance
