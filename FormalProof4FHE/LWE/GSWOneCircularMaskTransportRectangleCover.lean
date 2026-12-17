import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleFamily

/-! # Cancellation when each summand is covered on either side -/

open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
open Prediction Parity

variable {d : ℕ}
local notation "B" => Bits d

theorem linear_sum {ι : Type} (A : Finset B) (a : B) (S : Finset ι) (f : ι → B → ℝ) :
    project A a (fun u ↦ ∑ i ∈ S, f i u) = ∑ i ∈ S, project A a (f i) := by
  simp only [project, Finset.mul_sum, Finset.expect_sum_comm]
  rw [Finset.sum_comm]

theorem character (A : Finset B) (a w : B) (c : ℝ) (h : w ∈ A) :
    project Aᶜ a (fun u ↦ (walsh w u : ℝ) * c) = 0 := by
  unfold project
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hn : t ≠ w := fun he ↦ Finset.mem_compl.mp ht (he.symm ▸ h)
  have ho : (∑ u, (walsh t u : ℝ) * walsh w u) = 0 := by
    have he := SearchFiber.orthogonal t w
    rw [ite_eq_right hn] at he
    rw [← he]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [walsh, Bool.and_comm]
  simp only [← mul_assoc, ← Finset.expect_mul, Fintype.expect_eq_sum_div_card,ho,
    zero_div, zero_mul, mul_zero]

/-- Each term can have arbitrary dependence on the other guess. -/
def Covered (A H : Finset B) (f : B → B → ℝ) : Prop :=
  (∃ w ∈ A, ∃ c : B → ℝ, ∀ u v, f u v = (walsh w u : ℝ) * c v) ∨
  (∃ w ∈ H, ∃ c : B → ℝ, ∀ u v, f u v = (walsh w v : ℝ) * c u)

theorem cancel (A H : Finset B) (a : B) (f : B → B → ℝ) (h : Covered A H f) :
    box Aᶜ Hᶜ a f = 0 := by
  unfold box
  rcases h with ⟨w,hw,c,hc⟩ | ⟨w,hw,c,hc⟩
  · have he (u : B) : project Hᶜ a (f u) = (walsh w u : ℝ) * project Hᶜ a c := by
      simp only [project,hc,Finset.mul_sum,Finset.mul_expect]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.expect_congr rfl fun v _ ↦ by ring
    simp_rw [he]
    exact character A a w _ hw
  have he (u : B) : project Hᶜ a (f u) = 0 := by
    rw [funext (hc u)]
    exact character H a w _ hw
  simp_rw [he]
  simp [project]

theorem cancel_sum {ι : Type} (A H : Finset B) (a : B) (f : B → B → ℝ)
    (S : Finset ι) (F : ι → B → B → ℝ)
    (he : ∀ u v, f u v = ∑ i ∈ S, F i u v) (hc : ∀ i ∈ S, Covered A H (F i)) :
    box Aᶜ Hᶜ a f = 0 := by
  have hi (u : B) : project Hᶜ a (f u) = ∑ i ∈ S, project Hᶜ a (F i u) := by
    rw [funext (he u)]
    exact linear_sum Hᶜ a S (fun i ↦ F i u)
  unfold box
  simp_rw [hi]
  rw [linear_sum Aᶜ a S (fun i u ↦ project Hᶜ a (F i u))]
  exact Finset.sum_eq_zero fun i h ↦ cancel A H a (F i) (hc i h)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle

namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
open Prediction GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters


variable {r : ℕ → ℕ}
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (A H : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) →
    Bits (r k) → Finset (Bits (r k)))


theorem circular_of_cover (P : Polynomial ℕ)
    (ha : ∀ k z a, Parity.emptyBits ∈ A k z a) (hh : ∀ k z a, Parity.emptyBits ∈ H k z a)
    (hp : ∀ k z a, (A k z a).card * (H k z a).card ≤ P.eval k)
    (h : ∀ k z a, ∃ (m : ℕ) (F : Fin m → Bits (r k) → Bits (r k) → ℝ),
      (∀ u v, table (native k) (publicSamples k) (fresh k) (D k) (E k) z a u v =
        ∑ i, F i u v) ∧ (∀ i, Covered (A k z a) (H k z a) (F i)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (testCost D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff D E A H P ha hh hp hc).mpr
  have hr (k : ℕ) : rest D E A H k = 0 := by
    unfold rest residualBox
    rw [neg_eq_zero]
    refine Finset.expect_eq_zero fun z _ ↦ Finset.expect_eq_zero fun a _ ↦ ?_
    obtain ⟨m,F,he,hf⟩ := h k z a
    exact cancel_sum _ _ _ _ Finset.univ F he (fun i _ ↦ hf i)
  exact negligible_of_le (fun k ↦ by rw [hr,abs_zero,ENNReal.ofReal_zero]; exact bot_le) hc

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
