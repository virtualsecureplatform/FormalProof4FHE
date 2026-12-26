import FormalProof4FHE.LWE.GSWOneCircularNativeMirrorSingle

/-! # Weighted selection from an independent list -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeList
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW

/-! ## Changing a distribution by choosing one element of a list -/

section

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]

theorem coordinate (i : I) (f : X → ℝ) :
    (𝔼 z : I → X, f (z i)) = 𝔼 x, f x := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i (fun _ ↦ X)) _
    (fun p ↦ f p.1) (fun _ ↦ rfl)).trans ?_
  rw [NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]

theorem distinct (i j : I) (h : j ≠ i) (f g : X → ℝ) :
    (𝔼 z : I → X, f (z i) * g (z j)) = (𝔼 x, f x) * 𝔼 x, g x := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i (fun _ ↦ X)) _
    (fun p ↦ f p.1 * g (p.2 ⟨j,h⟩)) (fun _ ↦ rfl)).trans ?_
  rw [NativePad.avg_prod]
  simp only [← Finset.mul_expect,← Finset.expect_mul]
  exact congrArg ((𝔼 x, f x) * ·) (coordinate (I := {j // j ≠ i}) ⟨j,h⟩ g)

variable [Nonempty I]

theorem mean (f : X → ℝ) :
    (𝔼 z : I → X, 𝔼 i, f (z i)) = 𝔼 x, f x := by
  rw [Finset.expect_comm]
  simp only [coordinate,Finset.expect_const Finset.univ_nonempty]

omit [Nonempty I] in
theorem diagonal (w : X → ℝ) (h₁ : (𝔼 x, w x) = 1)
    (h₂ : (𝔼 x, w x ^ 2) ≤ (Fintype.card I : ℝ)) (i j : I) :
    (𝔼 z : I → X, w (z i) * w (z j)) ≤
      1 + if j = i then (Fintype.card I : ℝ) else 0 := by
  by_cases h : j = i
  · subst j
    simp only [← sq,ite_true]
    rw [coordinate i (fun x ↦ w x ^ 2)]
    linarith
  rw [distinct _ _ h,h₁,ite_eq_right h,one_mul,add_zero]

theorem second (w : X → ℝ) (h₁ : (𝔼 x, w x) = 1)
    (h₂ : (𝔼 x, w x ^ 2) ≤ (Fintype.card I : ℝ)) :
    (𝔼 z : I → X, (𝔼 i, w (z i))^2) ≤ 2 := by
  simp only [sq,Finset.expect_mul,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
  rw [Finset.expect_comm]
  simp_rw [show ∀ z : I → X, ∀ j, w (z j) * w (z i) = w (z i) * w (z j) from
    fun _ _ ↦ mul_comm _ _]
  refine (Finset.expect_le_expect fun j _ ↦ diagonal w h₁ h₂ i j).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [div_self (by positivity)]
  norm_num

theorem choose_one (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h₁ : (𝔼 x, w x) = 1) (h₂ : (𝔼 x, w x ^ 2) ≤ (Fintype.card I : ℝ))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (g : (I → X) → I)
    (hg : ∀ (z : I → X) i, f (z i) ≤ f (z (g z))) :
    (𝔼 x, w x * f x)^2 ≤ 2 * 𝔼 z : I → X, f (z (g z)) := by
  let W := fun z : I → X ↦ 𝔼 i, w (z i)
  let F := fun z : I → X ↦ f (z (g z))
  have hle : (𝔼 x, w x * f x) ≤ 𝔼 z, W z * F z := by
    rw [← mean (I := I) (fun x ↦ w x * f x)]
    refine Finset.expect_le_expect fun z _ ↦ ?_
    unfold W
    rw [Finset.expect_mul]
    exact Finset.expect_le_expect fun i _ ↦ mul_le_mul_of_nonneg_left (hg z i) (hw _)
  have hnn : 0 ≤ 𝔼 x, w x * f x :=
    Finset.expect_nonneg fun _ _ ↦ mul_nonneg (hw _) (hf _).1
  refine (pow_le_pow_left₀ hnn hle 2).trans
    ((Finset.expect_mul_sq_le_sq_mul_sq Finset.univ W F).trans ?_)
  refine mul_le_mul (second w h₁ h₂) (Finset.expect_le_expect fun z _ ↦ ?_)
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  exact pow_le_of_le_one (hf _).1 (hf _).2 (by decide)

variable {Y : Type} [Fintype Y] [Nonempty Y]

theorem select (w f : Y → X → ℝ)
    (hw : ∀ y x, 0 ≤ w y x)
    (h₁ : ∀ y, (𝔼 x, w y x) = 1)
    (h₂ : ∀ y, (𝔼 x, w y x ^ 2) ≤ (Fintype.card I : ℝ))
    (hf : ∀ y x, 0 ≤ f y x ∧ f y x ≤ 1)
    {ε : ℝ} (he : ∀ (z : I → X) (a : Y → I), (𝔼 y, f y (z (a y))) ≤ ε) :
    (𝔼 y, 𝔼 x, w y x * f y x)^2 ≤ 2 * ε := by
  have ht (y : Y) (z : I → X) : ∃ i, ∀ j, f y (z j) ≤ f y (z i) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ f y (z i)) Finset.univ_nonempty
    exact ⟨i,fun j ↦ hi j (Finset.mem_univ _)⟩
  choose a ha using ht
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y ↦ (1:ℝ))
    (fun y ↦ 𝔼 x, w y x * f y x)
  simp only [one_mul,one_pow,Finset.expect_const Finset.univ_nonempty] at h
  refine h.trans ((Finset.expect_le_expect fun y _ ↦
    choose_one (w y) (f y) (hw y) (h₁ y) (h₂ y) (hf y) (a y) (ha y)).trans ?_)
  rw [← Finset.mul_expect,Finset.expect_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun z _ ↦ he z (fun y ↦ a y z)) (by norm_num)

end

/-! ## Independent weighted coordinates and their second moments -/

section

variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]

theorem tuple (w : J → X → ℝ) (z : J → X → Y)
    (h : ∀ (j : J) (F : Y → ℝ), (𝔼 y, F y) = 𝔼 x, w j x * F (z j x))
    (F : (J → Y) → ℝ) :
    (𝔼 y, F y) = 𝔼 x : J → X, (∏ j, w j (x j)) * F (fun j ↦ z j (x j)) := by
  classical
  let t := fun (a y : Y) ↦ if a = y then (1:ℝ) else 0
  have ht (a : J → Y) : F a = ∑ y : J → Y, (∏ j, t (a j) (y j)) * F y := by
    symm
    rw [Finset.sum_eq_single a]
    · simp [t]
    · intro y _ hy
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm hy)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (show t (a j) (y j) = 0 from ite_eq_right hj),
        zero_mul]
    simp
  conv_lhs => arg 2; ext y; rw [ht]
  conv_rhs => arg 2; ext x; rhs; rw [ht]
  simp only [Finset.mul_sum,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [← mul_assoc,← Finset.expect_mul,← Finset.prod_mul_distrib]
  rw [NativeDouble.prod_mean (fun j u ↦ t u (y j)),
    NativeDouble.prod_mean (fun j x ↦ w j x * t (z j x) (y j))]
  exact congrArg (· * F y) (Finset.prod_congr rfl fun j _ ↦ h j (fun u ↦ t u (y j)))

theorem cost (w : J → X → ℝ) {D : ℝ}
    (h : ∀ j, (𝔼 x, w j x ^ 2) ≤ D) :
    (𝔼 x : J → X, (∏ j, w j (x j))^2) ≤ D ^ Fintype.card J := by
  simp only [← Finset.prod_pow]
  rw [NativeDouble.prod_mean (fun j x ↦ w j x ^ 2)]
  refine le_trans (Finset.prod_le_prod₀
    (fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (fun j _ ↦ h j)) ?_
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeList
