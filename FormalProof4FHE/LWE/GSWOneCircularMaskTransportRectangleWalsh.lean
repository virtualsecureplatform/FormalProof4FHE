import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleLaw

/-! # Two-sided Walsh truncation at the intersection of two constant slices -/

open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
open Prediction Parity

variable {d : ℕ}
local notation "B" => Bits d

noncomputable def project (A : Finset B) (a : B) (f : B → ℝ) :=
  ∑ w ∈ A, (walsh w a : ℝ) * (𝔼 u, (walsh w u : ℝ) * f u)

theorem split_project (A : Finset B) (a : B) (f : B → ℝ) :
    project A a f + project Aᶜ a f = f a := by
  rw [project, project, Finset.sum_add_sum_compl]
  simp only [Finset.mul_expect, ← mul_assoc, ← Finset.expect_sum_comm,
    ← Finset.sum_mul, SearchFiber.orthogonal]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem constant (A : Finset B) (a : B) (c : ℝ) (h : emptyBits ∈ A) :
    project A a (fun _ ↦ c) = c := by
  have hw (w : B) : (∑ u, (walsh w u : ℝ)) =
      if w = emptyBits then (Fintype.card B : ℝ) else 0 := by
    rw [← Parity.orthogonal w]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [walsh, Bool.and_comm]
  unfold project
  simp only [← Finset.expect_mul, Fintype.expect_eq_sum_div_card, hw]
  rw [Finset.sum_eq_single_of_mem emptyBits h]
  · simp [walsh,emptyBits,bitSign]
  intro w _ hw'
  simp [hw']

theorem project_sq (A : Finset B) (a : B) (f : B → ℝ) :
    (project A a f)^2 ≤ (A.card:ℝ) * (𝔼 u, (f u)^2) := by
  have hu (w : B) : (walsh w a : ℝ)^2 = 1 := by
    rcases Parity.unit w a with h | h <;> norm_num [h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq A (fun w ↦ (walsh w a : ℝ))
    (fun w ↦ 𝔼 u, (walsh w u : ℝ) * f u)).trans ?_
  simp only [hu, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun _ _ _ ↦ sq_nonneg _)).trans_eq ?_
  simp only [Fintype.expect_eq_sum_div_card]
  exact SearchFiber.parseval f

noncomputable def box (A H : Finset B) (a : B) (f : B → B → ℝ) :=
  project A a fun u ↦ project H a (f u)

theorem corner (A H : Finset B) (a : B) (f : B → B → ℝ) (t : ℝ)
    (ha : emptyBits ∈ A) (hh : emptyBits ∈ H)
    (hl : ∀ v, f a v = t) (hr : ∀ u, f u a = t) :
    t + box Aᶜ Hᶜ a f = box A H a f := by
  have he := split_project A a (fun u ↦ project Hᶜ a (f u))
  have hz := split_project H a (f a)
  rw [show f a = fun _ ↦ t from funext hl, constant H a t hh] at hz
  rw [show f a = fun _ ↦ t from funext hl, show project Hᶜ a (fun _ ↦ t) = 0 by linarith] at he
  have hs : box A H a f + box A Hᶜ a f = t := by
    rw [← constant A a t ha]
    have hadd (x y : B → ℝ) :
        project A a x + project A a y = project A a (fun u ↦ x u + y u) := by
      simp only [project, mul_add, Finset.expect_add_distrib, Finset.sum_add_distrib]
    rw [box, box, hadd]
    exact congrArg (project A a) (funext fun u ↦ (split_project H a (f u)).trans (hr u))
  unfold box at *
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
