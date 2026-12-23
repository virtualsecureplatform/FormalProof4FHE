import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackNonlinear

/-! # Distinct fixed points from an arbitrary candidate sampler -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler
open Prediction

variable {n m : ℕ} (g R : Map n)
open Distinct (Seeds swap)

def test (a : Seeds n m) (i : Fin m) : Bool :=
  decide (g (R (a i)) = R (a i)) &&
    decide (∀ j, j ≠ i → R (a j) ≠ R (a i))

noncomputable def score (a : Seeds n m) (i : Fin m) : ℝ :=
  if test g R a i then 1 else 0

theorem count (a : Seeds n m) :
    ∑ i, score g R a i ≤ ((roots g).card : ℝ) := by
  let S := Finset.univ.filter fun i ↦ test g R a i = true
  have hc : S.card ≤ (roots g).card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ R (a i))
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1⟩
    intro i hi j _ he
    have hh := (Finset.mem_filter.mp hi).2
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact by_contra fun h ↦ hh.2 j (Ne.symm h) he.symm
  simpa [score,S] using (show (S.card : ℝ) ≤ (roots g).card by exact_mod_cast hc)

noncomputable def prob (s : Bits n) : ℝ := 𝔼 a, if R a = s then 1 else 0

def Balanced (s : Bits n) : Prop := ∀ a, prob R (R a) = prob R s

noncomputable def density : ℝ := 𝔼 a, if g (R a) = R a then 1 else 0

noncomputable def credit (s : Bits n) : ℝ :=
  if Balanced R s then density g R else 0

theorem positive (s : Bits n) : 0 ≤ credit g R s := by
  unfold credit
  split
  · refine Finset.expect_nonneg fun _ _ ↦ ?_
    split <;> norm_num
  exact le_rfl

noncomputable def clash (a : Seeds n m) (i j : Fin m) : ℝ :=
  if j ≠ i ∧ R (a j) = R (a i) then 1 else 0

theorem nn (s : Bits n) : 0 ≤ prob R s := by
  refine Finset.expect_nonneg fun _ _ ↦ ?_
  split <;> norm_num

theorem collision {s : Bits n} (hR : Balanced R s) (i j : Fin m) :
    (𝔼 a, clash R a i j) ≤ prob R s := by
  by_cases h : j = i
  · subst j; simpa [clash] using nn R s
  let H := fun x : Seeds n m × Bits n ↦ clash R x.1 i j
  let K := fun x : Seeds n m × Bits n ↦ if R x.2 = R (x.1 i) then (1:ℝ) else 0
  have he : (𝔼 x, H x) = 𝔼 x, K x := by
    refine Fintype.expect_equiv (swap j) _ _ fun x ↦ ?_
    simp [swap,H,K,clash,h,Function.update_of_ne (Ne.symm h)]
  have ha (a : Seeds n m) : (𝔼 z, K (a,z)) = prob R s :=
    hR (a i)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simp only [ha,Finset.expect_const Finset.univ_nonempty] at he
  simpa [H] using he.le

theorem cover (a : Seeds n m) (i : Fin m) :
    (if g (R (a i)) = R (a i) then (1:ℝ) else 0) ≤ score g R a i + ∑ j, clash R a i j := by
  have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ clash R a i j := by
    unfold clash; split <;> norm_num
  by_cases h : ∀ j, j ≠ i → R (a j) ≠ R (a i)
  · simp only [score,test,decide_eq_true h,Bool.and_true,decide_eq_true_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hl : 1 ≤ ∑ l, clash R a i l :=
    le_trans (by simp [clash,hj,he]) (Finset.single_le_sum hn (Finset.mem_univ j))
  refine le_trans ?_ (hl.trans (le_add_of_nonneg_left (by unfold score; split <;> norm_num)))
  split <;> norm_num

theorem marginal (i : Fin m) (F : Bits n → ℝ) :
    (𝔼 a : Seeds n m, F (a i)) = 𝔼 b, F b := by
  have he : (𝔼 x : Seeds n m × Bits n, F (x.1 i)) = 𝔼 x : Seeds n m × Bits n, F x.2 :=
    Fintype.expect_equiv (swap i) _ _ fun _ ↦ rfl
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

theorem bound (s : Bits n) (i : Fin m) :
    credit g R s ≤ (𝔼 a, score g R a i) + m * prob R s := by
  unfold credit
  split
  next h =>
    have hc := Finset.expect_le_expect (s := (Finset.univ : Finset (Seeds n m)))
      (fun a _ ↦ cover g R a i)
    rw [Finset.expect_add_distrib,Finset.expect_sum_comm] at hc
    rw [density,← marginal i]
    refine hc.trans (add_le_add le_rfl ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ collision R h i j)
  exact add_nonneg (Finset.expect_nonneg fun _ _ ↦ by unfold score; split <;> norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (nn R s))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler
