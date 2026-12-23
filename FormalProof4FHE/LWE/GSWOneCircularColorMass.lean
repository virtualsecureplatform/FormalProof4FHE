import FormalProof4FHE.LWE.GSWOneCircularColorTest

/-! # Accounting for signed interactions at each order -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Color
open Interaction

variable {n : ℕ} (F : Groups n → ℝ) (r : ℕ)

noncomputable def occupancy (S : Groups n) :=
  𝔼 φ : Fin n → Palette r, if r < (S.image φ).card then (1:ℝ) else 0

theorem same_order (S T : Groups n) (he : S.card = T.card) :
    occupancy r S = occupancy r T := by
  let e := Fintype.equivOfCardEq (show Fintype.card ↥S = Fintype.card ↥T by
    simpa using he)
  let E := e.extendSubtype
  have him : S.image E = T := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact e.extendSubtype_mem j hj
    · rw [Finset.card_image_of_injective _ E.injective, he]
  symm
  let P := Equiv.arrowCongr E.symm (Equiv.refl (Palette r))
  refine Fintype.expect_equiv P _ _ fun φ ↦ ?_
  have hp : S.image (P φ) = T.image φ := by
    rw [← him, Finset.image_image]
    rfl
  rw [hp]

theorem weighted :
    tail F r = ∑ S : Groups n, occupancy r S * coeff F S := by
  rw [tail_eq]
  simp_rw [Finset.sum_filter]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [occupancy, Finset.expect_mul]

def order (n j : ℕ) := Finset.univ.filter (fun S : Groups n ↦ S.card = j)

noncomputable def total (j : ℕ) := ∑ S ∈ order n j, coeff F S

/-- Take the absolute value after summing all interactions of a given size. -/
noncomputable def normSum :=
  ∑ j ∈ Finset.range (n+1), (2:ℝ)^j * |total F j|

theorem mass_bound [NeZero r] :
    2^r * |tail F r| ≤ normSum F := by
  have hr : ∀ S ∈ (Finset.univ : Finset (Groups n)), S.card ∈ Finset.range (n+1) := by
    intro S _
    have h := Finset.card_le_univ S
    simpa using Nat.lt_succ_of_le (show S.card ≤ n by simpa using h)
  rw [weighted, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hr]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity :
    (0:ℝ) ≤ 2^r)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change 2^r * |∑ S ∈ order n j, occupancy r S * coeff F S| ≤ _
  rcases (order n j).eq_empty_or_nonempty with hu | ⟨T,ht⟩
  · simp [hu, total]
  have hj : T.card = j := (Finset.mem_filter.mp ht).2
  have hf : (∑ S ∈ order n j, occupancy r S * coeff F S) = occupancy r T * total F j := by
    rw [total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hs ↦ by
      rw [same_order r S T ((Finset.mem_filter.mp hs).2.trans hj.symm)]
  rw [hf, abs_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases h : r ≤ j
  · refine (mul_le_of_le_one_right (by positivity) ?_).trans
      (pow_le_pow_right₀ (by norm_num) h)
    unfold occupancy
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun φ _ ↦ ?_)
    split <;> norm_num
  · have hz : occupancy r T = 0 := by
      unfold occupancy
      refine Finset.expect_eq_zero fun φ _ ↦ ite_eq_right ?_
      exact not_lt.mpr (Finset.card_image_le.trans (hj.le.trans (le_of_not_ge h)))
    rw [hz, abs_zero, mul_zero]
    positivity

end FormalProof4FHE.LWE.GSWOneCircular.Color
