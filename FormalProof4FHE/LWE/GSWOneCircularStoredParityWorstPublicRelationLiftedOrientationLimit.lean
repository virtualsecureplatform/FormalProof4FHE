import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationTwoOrders

/-! # A limitation of estimates that only use the conditional acceptance table

The example is a function of two plaintext strings. No observer on stored
views is constructed or assumed.
-/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
open Tangent.Clique.Direct.Reorder (template orbit_bound)
namespace Limit
variable {n m : ℕ}
local notation "V" => Bits n
local notation "G" => Equiv.Perm (Fin n)

noncomputable def test (s t : V) : ℝ :=
  if s = t ∧ s ≠ fun _ ↦ false then 1 else 0

theorem range_test (s t : V) : 0 ≤ test s t ∧ test s t ≤ 1 := by
  unfold test
  split <;> norm_num

theorem zero_test (s : V) : test s (fun _ ↦ false) = 0 := by simp [test]

theorem fixed (f : Bits m → Bits n) (hf : Function.Injective f) (t : V) :
    (∑ a, |test (f a) t|) ≤ 1 := by
  by_cases ht : ∃ a, f a = t
  · obtain ⟨a,rfl⟩ := ht
    rw [Finset.sum_eq_single a]
    · rw [abs_of_nonneg (range_test _ _).1]
      exact (range_test _ _).2
    · intro b _ hb
      simp [test,hf.ne hb]
    simp
  push Not at ht
  simp [test,ht]

theorem menu {q : ℕ} (f : Bits m → Bits n) (hf : Function.Injective f)
    (book : Fin q → Bits n) (pick : Bits m → Fin q) :
    (𝔼 a, |test (f a) (book (pick a))|) ≤ (q:ℝ) * (1/2)^m := by
  rw [Fintype.expect_eq_sum_div_card]
  have h : (∑ a, |test (f a) (book (pick a))|) ≤ (q:ℝ) := by
    calc
      _ ≤ ∑ a, ∑ i, |test (f a) (book i)| := Finset.sum_le_sum fun a _ ↦
        Finset.single_le_sum (f := fun i ↦ |test (f a) (book i)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (pick a))
      _ = _ := Finset.sum_comm
      _ ≤ ∑ _i : Fin q, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ fixed f hf (book i)
      _ = _ := by simp
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  simp [Bits,div_eq_mul_inv]

theorem one (f : Bits m → Bits n) (hf : Function.Injective f) (t : V) :
    (𝔼 a, |test (f a) t|) ≤ (1/2:ℝ)^m := by
  simpa using menu f hf (fun _ : Fin 1 ↦ t) (fun _ ↦ 0)

theorem all_mixed (n m : ℕ) :
    Mixed m [] (signedMean (test (n := n))) ((1/2:ℝ)^m) := by
  apply Pairs.high_order
  intro q x t
  refine one _ ?_ t
  intro a b he
  exact congrArg Prod.fst (q.assemble.injective he)

theorem diagonal (n : ℕ) :
    signedMean (test (n := n)) 1 = 1 - (1/2:ℝ)^n := by
  have he (s : Bits n) : test s (s ∘ (1 : Equiv.Perm (Fin n))) =
      1 - (if s = fun _ ↦ false then 1 else 0 : ℝ) := by
    change test s s = _
    by_cases h : s = fun _ ↦ false <;> simp [test,h]
  simp_rw [signedMean,he,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card]
  simp [Bits]

theorem mean (n : ℕ) :
    massAbs (signedMean (test (n := n))) ≤ ((n:ℝ)+1) * (1/2:ℝ)^n := by
  unfold massAbs signedMean
  refine le_trans (Finset.expect_le_expect (fun σ _ ↦ Finset.abs_expect_le _ _)) ?_
  rw [Finset.expect_comm]
  have h (s : Bits n) := orbit_bound s (fun t ↦ |test s t|) (fun _ ↦ abs_nonneg _)
  refine le_trans (Finset.expect_le_expect fun s _ ↦ h s) ?_
  rw [← Finset.mul_expect,Finset.expect_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.expect_le Finset.univ_nonempty fun j _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun σ _ ↦
    one id Function.injective_id (template j ∘ σ)

end Limit

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
