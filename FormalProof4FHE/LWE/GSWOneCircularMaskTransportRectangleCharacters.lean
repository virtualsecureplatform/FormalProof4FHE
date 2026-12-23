import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleGridFamily
import FormalProof4FHE.LWE.GSWOneCircularSearchEnergy

/-! # Averaging a Walsh character on the row or column groups -/

open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
open Prediction Parity Interaction

variable {n m d : ℕ}
local notation "B" => Bits n

def touched (fit : d * (m*m) ≤ n) (side : Bool) (w : B) :=
  Finset.univ.filter fun i : Fin m ↦ ∃ t ∈ strip fit side {i}, w t = true

theorem free_bit (U : Groups n) (s w : B) (i : Fin n) (hi : i ∈ U) (hw : w i = true) :
    (𝔼 y, (walsh w (replace U s y) : ℝ)) = 0 := by
  have neg (a : Bits n) :
      walsh w (replace U s (toggle i a)) = -walsh w (replace U s a) := by
    let f (b : Bits n) (j : Fin n) := bitSign (w j && replace U s b j)
    change (∏ j, f (toggle i a) j) = -(∏ j, f a j)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (f a) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, f (toggle i a) j) =
        ∏ j ∈ Finset.univ.erase i, f a j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [f,replace,toggle,(Finset.mem_erase.mp hj).1]
    rw [he]
    cases ha : a i <;> simp [f,replace,toggle,hi,hw,ha,bitSign]
  rw [Fintype.expect_eq_sum_div_card]
  have he := Equiv.sum_comp (toggle i) (fun a ↦ (walsh w (replace U s a) : ℝ))
  simp only [neg,Int.cast_neg,Finset.sum_neg_distrib] at he
  exact div_eq_zero_iff.mpr (.inl (by linarith))

variable (fit : d * (m*m) ≤ n)

theorem strip_iff (side : Bool) (U : Groups m) (t : Fin n) :
    t ∈ strip fit side U ↔ ∃ i ∈ U, t ∈ strip fit side {i} := by
  simp [strip]

theorem average_character (side : Bool) (S : Groups m) (s w : B) :
    (𝔼 y, (walsh w (replace (strip fit side S) s y) : ℝ)) =
      (walsh w s : ℝ) * Sides.avoid (touched fit side w) S := by
  unfold Sides.avoid monomialAt
  split
  next h =>
    have he (y : B) : walsh w (replace (strip fit side S) s y) = walsh w s := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      by_cases ht : t ∈ strip fit side S
      · obtain ⟨i,hi,hi'⟩ := (strip_iff fit side S t).mp ht
        have hw : w t ≠ true := fun hw ↦ Finset.mem_compl.mp
          (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,t,hi',hw⟩)) hi
        simp [show w t = false by simp_all]
      simp [replace,ht]
    simp only [he,Finset.expect_const Finset.univ_nonempty,mul_one]
  next h =>
    simp only [Finset.subset_iff,Finset.mem_compl,not_forall,not_not] at h
    obtain ⟨i,hi,hi'⟩ := h
    obtain ⟨t,ht,hw⟩ := (Finset.mem_filter.mp hi).2
    rw [mul_zero]
    exact free_bit _ _ _ t ((strip_iff fit side S t).mpr ⟨i,hi',ht⟩) hw

noncomputable def transform (f : B → B → ℝ) (w : B × B) :=
  𝔼 u, 𝔼 v, (walsh w.1 u : ℝ) * walsh w.2 v * f u v

theorem inverse (f : B → B → ℝ) (u v : B) :
    f u v = ∑ w : B × B, (transform f w * walsh w.1 u) * walsh w.2 v := by
  simp only [transform, Finset.expect_mul, ← Finset.expect_sum_comm,Fintype.sum_prod_type]
  have he (x y : B) :
      (∑ i : B, ∑ j : B, (walsh i x : ℝ) * walsh j y * f x y * walsh i u * walsh j v) =
      (∑ i : B, (walsh i x : ℝ) * walsh i u) *
        (∑ j : B, (walsh j y : ℝ) * walsh j v) * f x y := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [he, SearchFiber.orthogonal,Fintype.expect_eq_sum_div_card,ite_mul,mul_ite,
    zero_mul, mul_zero, ite_div,zero_div, Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
