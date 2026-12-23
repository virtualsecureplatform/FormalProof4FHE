import FormalProof4FHE.LWE.GSWOneCircularReorderMatrixFamily

/-! # Cost of concentrating a permutation weight on the true messages -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
open Prediction Restriction
variable {n d : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "P" => Equiv.Perm (Fin d)

def bitsAt (s : Bits n) := ((join e Bool).symm s).1

noncomputable def hit (s : Bits n) (π : P) : ℝ :=
  if bitsAt e s ∘ π = bitsAt e s then 1 else 0

theorem one_target (y : Bits d) :
    (𝔼 s, if y = bitsAt e s then (1:ℝ) else 0) = 1 / 2^d := by
  have he : (𝔼 s, if y = bitsAt e s then (1:ℝ) else 0) =
      𝔼 z : Bits d × Bits (n-d), if y = z.1 then (1:ℝ) else 0 := by
    symm
    refine Fintype.expect_equiv (join e Bool) _ _ fun z ↦ ?_
    simp [bitsAt]
  rw [he,← Finset.univ_product_univ,Finset.expect_product]
  have hc (x : Bits d) : (𝔼 _ : Bits (n-d), if y = x then (1:ℝ) else 0) =
      (if y = x then (1:ℝ) else 0) := Finset.expect_const Finset.univ_nonempty _
  simp_rw [hc]
  rw [Fintype.expect_eq_sum_div_card]
  simp [Bits]

theorem collision :
    (𝔼 s, 𝔼 π, (hit e s π)^2) ≤ ((d:ℝ)+1) / 2^d := by
  let f := fun s (y : Bits d) ↦ if y = bitsAt e s then (1:ℝ) else 0
  have he (s : Bits n) (π : P) : (hit e s π)^2 = f s (bitsAt e s ∘ π) := by
    unfold hit f
    split <;> norm_num
  simp_rw [he]
  refine (Finset.expect_le_expect fun s _ ↦ orbit_bound (bitsAt e s) (f s)
    (fun _ ↦ by unfold f; split <;> norm_num)).trans_eq ?_
  rw [← Finset.mul_expect,Finset.expect_comm]
  conv_lhs =>
    arg 2
    enter [2,j]
    rw [Finset.expect_comm]
  simp only [f,one_target,Finset.expect_const Finset.univ_nonempty]
  ring

theorem concentration (w : Bits n → P → ℝ) :
    (2:ℝ)^d * (𝔼 s, 𝔼 π, w s π * hit e s π)^2 ≤
      ((d:ℝ)+1) * (𝔼 s, 𝔼 π, (w s π)^2) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Bits n × P ↦ w x.1 x.2) (fun x ↦ hit e x.1 x.2)
  simp only [← Finset.univ_product_univ,Finset.expect_product] at h
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 2^d),mul_comm ((d:ℝ)+1),mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (collision e)
    (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))

theorem exact_cost (w : Bits n → P → ℝ)
    (hn : ∀ s, (𝔼 π, w s π) = 1)
    (hs : ∀ s π, w s π ≠ 0 → move e π s = s) :
    (2:ℝ)^d ≤ ((d:ℝ)+1) * (𝔼 s, 𝔼 π, (w s π)^2) := by
  have he (s : Bits n) (π : P) : w s π * hit e s π = w s π := by
    by_cases h : w s π = 0
    · rw [h,zero_mul]
    have hm := hs s π h
    change s ∘ extend e π = s at hm
    rw [permuted] at hm
    have hb := congrArg (bitsAt e) hm
    simp only [bitsAt,fill,Equiv.symm_apply_apply] at hb
    rw [show hit e s π = 1 from ite_eq_left hb,mul_one]
  simpa only [he,hn,Finset.expect_const Finset.univ_nonempty,one_pow,mul_one] using
    concentration e w

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
