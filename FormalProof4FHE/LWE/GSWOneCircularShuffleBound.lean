import FormalProof4FHE.LWE.GSWOneCircularShuffleTest

/-! # Averaged signed coefficients and the matching-count bound -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction

variable {d : ℕ} (b m r : ℕ)
local notation "Rows" => Groups (d.choose 2)

noncomputable def product (A : Rows) (t : Layouts d b m) :=
  Sides.multiplier 1 r (touches (side t 1) A) *
  Sides.multiplier 1 r (touches (side t 0) A)

noncomputable def weight (A : Rows) :=
  (∑ t ∈ survivorsAt b m r A, product b m r A t) / Fintype.card (Layouts d b m)

theorem expansion (f : Groups (d.choose 2) → ℝ) :
    remainder b m r f = ∑ A, f A * weight b m r A := by
  classical
  have he (t : Layouts d b m) :
      project t r f = ∑ A, if survives r A t then f A * product b m r A t else 0 := by
    rw [← Finset.sum_filter]
    simp only [project, product, survives, mul_assoc]
    congr 2
  unfold remainder avg
  simp_rw [he]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_filter, weight, ← mul_div_assoc, Finset.mul_sum]
  rfl

noncomputable def cap (A : Rows) :=
  min 1 ((matchings r A).card / ((b:ℝ)^(2*r)))

theorem fraction_le (A : Rows) (hb : 0 < b) (hm : 0 < m) (hd : b*m + 4*r ≤ d) :
    ((survivorsAt b m r A).card : ℝ) / Fintype.card (Layouts d b m) ≤ cap b r A := by
  have h := survival b m r A hm hd
  apply le_min
  · by_cases hc : Fintype.card (Layouts d b m) = 0
    · simp [hc]
    apply (div_le_one (by positivity : (0:ℝ) < Fintype.card (Layouts d b m))).mpr
    exact_mod_cast Finset.card_le_univ (survivorsAt b m r A)
  · by_cases hc : Fintype.card (Layouts d b m) = 0
    · rw [hc, Nat.cast_zero, div_zero]
      positivity
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast h

theorem weight_bound (A : Rows) (hb : 0 < b) (hm : 0 < m) (hr : 0 < r)
    (hn : 1*r^2 ≤ b) (hd : b*m + 4*r ≤ d) :
    |weight b m r A| ≤ ((2*r+1 : ℕ) : ℝ)^2 * cap b r A := by
  have he (t : Layouts d b m) : |product b m r A t| ≤ ((2*r+1 : ℕ) : ℝ)^2 := by
    rw [product, abs_mul, Sides.kernel_eq 1 r hn, Sides.kernel_eq 1 r hn, sq]
    exact mul_le_mul (Sides.kernel_bound 1 r hr _) (Sides.kernel_bound 1 r hr _)
      (abs_nonneg _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fraction_le b m r A hb hm hd) (sq_nonneg _))
  rw [weight, abs_div, Nat.abs_cast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := survivorsAt b m r A) (fun t _ ↦ he t)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

noncomputable def mass (f : Groups (d.choose 2) → ℝ) :=
  ∑ A, |f A| * cap b r A

theorem bound (f : Groups (d.choose 2) → ℝ) (hb : 0 < b) (hm : 0 < m) (hr : 0 < r)
    (hn : 1*r^2 ≤ b) (hd : b*m + 4*r ≤ d) :
    |remainder b m r f| ≤ ((2*r+1 : ℕ) : ℝ)^2 * mass b r f := by
  rw [expansion, mass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
  rw [abs_mul, mul_left_comm _ |f A|]
  exact mul_le_mul_of_nonneg_left (weight_bound b m r A hb hm hr hn hd) (abs_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
