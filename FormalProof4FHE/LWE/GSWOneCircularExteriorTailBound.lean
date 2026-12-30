import FormalProof4FHE.LWE.GSWOneCircularLiveColumnsBound

/-! # An exponential bound on the weight of the exterior secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExteriorTail
open Finset
open GSWSelfKey Prediction
open LiveColumns (ones rare)

section

variable {l a z : ℕ}

/-- An exact exponential moment of the Hamming weight under the
uniform law on the exterior bits. -/
theorem moment (l : ℕ) :
    (𝔼 x : Bits l, (2/3 : ℝ)^(ones x).card) = (5/6)^l := by
  let w (_ : Fin l) (b : Bool) := if b then (2/3 : ℝ) else 1
  have he (x : Bits l) : (2/3 : ℝ)^(ones x).card = ∏ i, w i (x i) := by
    simp [w,prod_ite,ones,div_pow]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [he]
  rw [← Fintype.prod_sum w]
  simp only [w,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,prod_const,
    card_univ,Fintype.card_fin,Bits,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← div_pow]
  norm_num

/-- A convenient integer condition for bounding the lower tail.
Nine trials can cover four required ones in the moment bound.
Four additional trials give a factor of one half. -/
def Fits (l a z : ℕ) : Prop := 9*((a+3)/4) + 4*z ≤ l

theorem lower (h : Fits l a z) : (5/6 : ℝ)^l ≤ (2/3)^a * (1/2)^z := by
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num) h).trans ?_
  rw [pow_add,pow_mul,pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by norm_num) z)
    (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (by norm_num : (5/6 : ℝ)^9 ≤ (2/3)^4) _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem light (h : Fits l a z) : (𝔼 x : Bits l, rare a x) ≤ 1 / 2^z := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (2/3)^a)
  rw [mul_expect,show (1:ℝ) / 2^z = (1/2:ℝ)^z by rw [div_pow,one_pow]]
  refine le_trans ?_ ((moment l).le.trans (lower h))
  refine expect_le_expect fun x _ ↦ ?_
  unfold rare
  split
  · rw [mul_one]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [mul_zero]
  positivity

theorem average (h : Fits l a z) (F : Bits l → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ x, |F x| ≤ 1)
    (hf : ∀ x, a ≤ (ones x).card → |F x| ≤ ε) :
    |𝔼 x, F x| ≤ ε + 1 / 2^z := by
  have hp (x : Bits l) : |F x| ≤ ε + rare a x := by
    unfold rare
    split
    · exact (hb x).trans (le_add_of_nonneg_left he)
    · rename_i h'
      simpa only [add_zero] using hf x (not_lt.mp h')
  refine (abs_expect_le _ _).trans ((expect_le_expect (fun i _ ↦ hp i)).trans ?_)
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add le_rfl (light h)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExteriorTail
