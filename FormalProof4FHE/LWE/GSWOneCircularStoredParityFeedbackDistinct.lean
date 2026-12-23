import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackEliminateGates

/-! # Counting distinct fixed points found by repeated projections -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Distinct
open Prediction

variable {n m : ℕ} (g : Map n)
abbrev Seeds (n m : ℕ) := Fin m → Bits n

def test (a : Seeds n m) (i : Fin m) : Bool :=
  decide (g (solve g (a i)) = solve g (a i)) &&
    decide (∀ j, j ≠ i → solve g (a j) ≠ solve g (a i))

noncomputable def score (a : Seeds n m) (i : Fin m) : ℝ :=
  if test g a i then 1 else 0

theorem count (a : Seeds n m) :
    ∑ i, score g a i ≤ ((roots g).card : ℝ) := by
  let S := Finset.univ.filter fun i ↦ test g a i = true
  have hc : S.card ≤ (roots g).card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ solve g (a i))
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1⟩
    intro i hi j _ he
    have hh := (Finset.mem_filter.mp hi).2
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact by_contra fun h ↦ hh.2 j (Ne.symm h) he.symm
  simpa [score,S] using (show (S.card : ℝ) ≤ (roots g).card by exact_mod_cast hc)

def swap (j : Fin m) : Equiv (Seeds n m × Bits n) (Seeds n m × Bits n) :=
  let f := fun v : Seeds n m × Bits n ↦ (Function.update v.1 j v.2,v.1 j)
  have hi : Function.Involutive f := by
    intro v
    simp [f]
  ⟨f,f,hi,hi⟩

noncomputable def clash (a : Seeds n m) (i j : Fin m) : ℝ :=
  if j ≠ i ∧ solve g (a j) = solve g (a i) then 1 else 0

theorem nn (s : Bits n) : 0 ≤ chance g s := by
  refine Finset.expect_nonneg fun _ _ ↦ ?_
  split <;> norm_num

theorem collision {s : Bits n} (hg : Flat g) (hs : g s = s) (i j : Fin m) :
    (𝔼 a, clash g a i j) ≤ chance g s := by
  by_cases h : j = i
  · subst j; simpa [clash] using nn g s
  let H := fun x : Seeds n m × Bits n ↦ clash g x.1 i j
  let K := fun x : Seeds n m × Bits n ↦ if solve g x.2 = solve g (x.1 i) then (1:ℝ) else 0
  have he : (𝔼 x, H x) = 𝔼 x, K x := by
    refine Fintype.expect_equiv (swap j) _ _ fun x ↦ ?_
    simp [swap,H,K,clash,h,Function.update_of_ne (Ne.symm h)]
  have ha (a : Seeds n m) : (𝔼 z, K (a,z)) = chance g s :=
    (equal hg hs (fixed hg hs (a i))).symm
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at he
  simp only [ha,Finset.expect_const Finset.univ_nonempty] at he
  simpa [H] using he.le

theorem cover {s : Bits n} (hg : Flat g) (hs : g s = s) (a : Seeds n m) (i : Fin m) :
    1 ≤ score g a i + ∑ j, clash g a i j := by
  have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ clash g a i j := by
    unfold clash; split <;> norm_num
  by_cases h : ∀ j, j ≠ i → solve g (a j) ≠ solve g (a i)
  · simp only [score,test,decide_eq_true (fixed hg hs _),decide_eq_true h,
      Bool.true_and,ite_true]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hl : 1 ≤ ∑ l, clash g a i l :=
    le_trans (by simp [clash,hj,he]) (Finset.single_le_sum hn (Finset.mem_univ j))
  exact hl.trans (le_add_of_nonneg_left (by unfold score; split <;> norm_num))

theorem bound (s : Bits n) (i : Fin m) :
    (if Flat g ∧ g s = s then (1:ℝ) else 0) ≤
      (𝔼 a, score g a i) + m * chance g s := by
  split
  next h =>
    have hc := Finset.le_expect (s := (Finset.univ : Finset (Seeds n m))) Finset.univ_nonempty
      (fun a _ ↦ cover g h.1 h.2 a i)
    rw [Finset.expect_add_distrib,Finset.expect_sum_comm] at hc
    refine hc.trans (add_le_add le_rfl ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ collision g h.1 h.2 i j)
  exact add_nonneg (Finset.expect_nonneg fun _ _ ↦ by unfold score; split <;> norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (nn g s))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Distinct
