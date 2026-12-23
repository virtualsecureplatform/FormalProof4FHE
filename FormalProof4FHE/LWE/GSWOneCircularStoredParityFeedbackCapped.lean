import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSplitMenu

/-! # Counting accessible fixed points without a uniformity hypothesis -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Capped
open Prediction
open Distinct (Seeds swap)

variable {n m : ℕ} (g R : Map n) (c : ℝ)

/-- The mass on fixed points, with each output charged at most c. -/
noncomputable def mass := ∑ y ∈ roots g, min (prob R y) c

noncomputable def weight (y : Bits n) := min (prob R y) c / prob R y

theorem nonneg (hc : 0 ≤ c) : 0 ≤ mass g R c :=
  Finset.sum_nonneg fun y _ ↦ le_min (nn R y) hc

theorem unit (y : Bits n) : weight R c y ≤ 1 := by
  unfold weight
  rcases (nn R y).eq_or_lt with h | h
  · simp [← h]
  exact (div_le_one h).mpr (min_le_left _ _)

theorem scale (hc : 0 ≤ c) (y : Bits n) :
    weight R c y * prob R y = min (prob R y) c := by
  unfold weight
  rcases (nn R y).eq_or_lt with h | h
  · simp [← h,hc]
  exact div_mul_cancel₀ _ h.ne'

theorem expand (hc : 0 ≤ c) :
    mass g R c = 𝔼 x, weight R c (R x) * (if g (R x) = R x then (1:ℝ) else 0) := by
  have he (y : Bits n) : min (prob R y) c =
      𝔼 x, weight R c y * (if R x = y then (1:ℝ) else 0) := by
    rw [← Finset.mul_expect]
    exact (scale R c hc y).symm
  unfold mass
  simp_rw [he]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  simp [roots]

theorem collision (hc : 0 ≤ c) (i j : Fin m) :
    (𝔼 a : Seeds n m, weight R c (R (a i)) * clash R a i j) ≤ c := by
  by_cases h : j = i
  · subst j; simpa [clash] using hc
  let H := fun x : Seeds n m × Bits n ↦ weight R c (R (x.1 i)) * clash R x.1 i j
  let K := fun x : Seeds n m × Bits n ↦ weight R c (R (x.1 i)) *
    (if R x.2 = R (x.1 i) then (1:ℝ) else 0)
  have he : (𝔼 x, H x) = 𝔼 x, K x := by
    refine Fintype.expect_equiv (swap j) _ _ fun x ↦ ?_
    simp [swap,H,K,clash,h,Function.update_of_ne (Ne.symm h)]
  have ha (a : Seeds n m) : (𝔼 z, K (a,z)) ≤ c := by
    simp only [K]
    rw [← Finset.mul_expect]
    exact (scale R c hc _).le.trans (min_le_right _ _)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  have hu := he.le.trans (Finset.expect_le Finset.univ_nonempty (fun a _ ↦ ha a))
  simpa [H] using hu

theorem bound (hc : 0 ≤ c) (i : Fin m) :
    mass g R c ≤ (𝔼 a, Sampler.score g R a i) + m * c := by
  have hp (a : Seeds n m) (_ : a ∈ Finset.univ) :
      weight R c (R (a i)) * (if g (R (a i)) = R (a i) then (1:ℝ) else 0) ≤
        Sampler.score g R a i + ∑ j, weight R c (R (a i)) * clash R a i j := by
    have hn : 0 ≤ weight R c (R (a i)) :=
      div_nonneg (le_min (nn R _) hc) (nn R _)
    apply (mul_le_mul_of_nonneg_left (cover g R a i) hn).trans
    rw [mul_add,Finset.mul_sum]
    exact add_le_add (mul_le_of_le_one_left (by unfold Sampler.score; split <;> norm_num)
      (unit R c _)) le_rfl
  have he := Finset.expect_le_expect hp
  rw [Finset.expect_add_distrib,Finset.expect_sum_comm] at he
  rw [expand g R c hc,← marginal i]
  apply he.trans
  refine add_le_add le_rfl ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ collision R c hc i j)

theorem secret (s : Bits n) (hs : g s = s) :
    prob R s ≤ mass g R (prob R s) := by
  have hm : s ∈ roots g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun y ↦ min (prob R y) (prob R s))
    (fun _ _ ↦ le_min (nn R _) (nn R _)) hm)
  exact (min_self _).ge

theorem dominates (s : Bits n) :
    credit g R s ≤ mass g R (prob R s) := by
  unfold credit
  split
  next hb =>
    have he : ∀ x, weight R (prob R s) (R x) = 1 := by
      intro x
      have hp : 0 < prob R (R x) := by
        unfold prob
        rw [Fintype.expect_eq_sum_div_card]
        refine div_pos (Finset.sum_pos' (fun _ _ ↦ ?_) ⟨x,Finset.mem_univ _,?_⟩) (by positivity)
        · split <;> norm_num
        simp
      unfold weight
      rw [← hb x,min_self,div_self hp.ne']
    rw [expand g R _ (nn R s)]
    simp only [density,he,one_mul,le_refl]
  exact nonneg g R _ (nn R s)

/-- This includes all fixed points whose sampling probability is at most
that of the secret, plus a capped contribution from the larger ones. -/
theorem partition (s : Bits n) :
    mass g R (prob R s) =
      (∑ y ∈ (roots g).filter (fun y ↦ prob R y ≤ prob R s), prob R y) +
      (((roots g).filter (fun y ↦ ¬prob R y ≤ prob R s)).card : ℝ) * prob R s := by
  unfold mass
  rw [← Finset.sum_filter_add_sum_filter_not (roots g) (fun y ↦ prob R y ≤ prob R s)]
  congr 1
  · exact Finset.sum_congr rfl fun y hy ↦ min_eq_left (Finset.mem_filter.mp hy).2
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun y hy ↦ min_eq_right (le_of_not_ge (Finset.mem_filter.mp hy).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Capped
