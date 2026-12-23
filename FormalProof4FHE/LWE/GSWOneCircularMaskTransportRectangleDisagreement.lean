import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleAnchor

/-! # A common guess projects onto equal frequencies on its support -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
open Prediction Parity Interaction GSWSampling GSWSelfKey Tangent Tangent.Clique
  Extrapolate

variable {n m d : ℕ}
local notation "B" => Bits n

def disagreement (w : B × B) := Finset.univ.filter fun i ↦ w.1 i ≠ w.2 i

theorem product (x y s : B) :
    (walsh x s : ℝ) * walsh y s = walsh (combine x y) s := by
  rw [← Int.cast_mul]
  congr 1
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold combine
  cases x i <;> cases y i <;> cases s i <;> rfl

theorem average_at (W : Groups n) (s : B) (f : B → B → ℝ) (w : B × B) :
    (𝔼 y, atSecret (replace W s y) f w) =
      atSecret s f w * Sides.avoid (disagreement w) W := by
  simp only [atSecret, mul_assoc, product, ← Finset.mul_expect]
  congr 1
  unfold Sides.avoid monomialAt
  split
  next h =>
    have he (y : B) : walsh (combine w.1 w.2) (replace W s y) =
        walsh (combine w.1 w.2) s := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ W
      · have heq : w.1 i = w.2 i := by
          by_contra hh
          exact Finset.mem_compl.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) hi
        simp [combine,heq]
      simp [replace,hi]
    simp only [he, Finset.expect_const Finset.univ_nonempty,mul_one]
  next h =>
    simp only [Finset.subset_iff, Finset.mem_compl, not_forall, not_not] at h
    obtain ⟨i,hi,hi'⟩ := h
    have hn := (Finset.mem_filter.mp hi).2
    rw [mul_zero]
    apply free_bit _ _ _ i hi'
    unfold combine
    cases hx : w.1 i <;> cases hy : w.2 i <;> simp_all

variable (fit : d * (m*m) ≤ n) {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

noncomputable def face (W : Groups n) (S T : Groups m) :=
  changeAt g p χ D W (strip fit true S) (strip fit false T)

theorem expansion (W : Groups n) (S T : Groups m) :
    face fit g p χ D W S T =
      ∑ w : B × B, ((amplitude g p χ D w * Sides.avoid (disagreement w) W) *
        Sides.avoid (touched fit true w.1) S) * Sides.avoid (touched fit false w.2) T := by
  simp only [amplitude, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have he (y : B) :
      score (Twin.fixed χ M s) (control g p D (strip fit true S) (strip fit false T)
        (replace W s y)) - score (Twin.fixed χ M s) (liftObserver g n p D) =
        ∑ w : B × B, (atSecret (replace W s y) (response g p χ D s) w *
          Sides.avoid (touched fit true w.1) S) * Sides.avoid (touched fit false w.2) T := by
    rw [← average fit S T (replace W s y) (response g p χ D s),control,Direct.Square.mix_score,
      ← Finset.univ_product_univ, Finset.expect_product]
    simp only [response, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [anchor,Direct.Square.mix_score]
  have he' := congrArg (fun f : B → ℝ ↦ 𝔼 y, f y) (funext he)
  simp only [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sum_comm, ← Finset.expect_mul,average_at] at he'
  exact he'

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
