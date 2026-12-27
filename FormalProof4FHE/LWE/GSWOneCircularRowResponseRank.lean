import FormalProof4FHE.LWE.GSWOneCircularHintWordsSecurity

/-! # Restricting the mask rows and the response to the same additive group -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.RowResponse
open LeftoverHash (binarySubsetSum)
open RowAverages (shift profile)
open NativeSpan (applyRow mass)
open AdditiveColumns (combine expand)

/-! ## Orthogonal responses to arbitrary shifts at each subset of rows -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
local notation "S" => I → Bool
local notation "Rows" => I → G
local notation "size" => (Fintype.card G : ℝ)

noncomputable def change (K : G → G → ℝ) (u v : G) (s : S) (A : Rows) (x : G) :=
  K (u + binarySubsetSum A s) x - K (v + binarySubsetSum A s) x

theorem cancel (K : G → G → ℝ) (u v w z : G) (s t : S)
    (i : I) (hs : s i = true) (ht : t i = false) (x : G) :
    (𝔼 A, change K u v s A x * change K w z t A x) = 0 := by
  let c := fun A ↦ change K w z t A x
  have hc (A : Rows) : c (A+Pi.single i (u-v)) = c A := by
    simp [c,change,shift,ht]
  change (𝔼 A, (K (u + binarySubsetSum A s) x - K (v + binarySubsetSum A s) x) * c A) = 0
  simp only [sub_mul,Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.expect_equiv (Equiv.addRight (Pi.single i (u-v))) _ _ fun A ↦ ?_
  rw [Equiv.coe_addRight,hc,shift,ite_eq_left hs]
  rw [show v + (binarySubsetSum A s + (u-v)) = u + binarySubsetSum A s by abel]

theorem orthogonal (K : G → G → ℝ) (u v w z : G) (s t : S) (hst : s ≠ t) (x : G) :
    (𝔼 A, change K u v s A x * change K w z t A x) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hst
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (change K u v s _ _)]
    exact cancel _ _ _ _ _ _ _ _ ht hs _
  exact cancel _ _ _ _ _ _ _ _ hs ht _

theorem uniform (f : G → ℝ) (s : S) (hs : s ≠ (fun _ ↦ false)) (u : G) :
    (𝔼 A, f (u + binarySubsetSum A s)) = 𝔼 x, f x := by
  have ht := RowAverages.independent hs u f
  have hz (A : Rows) : binarySubsetSum A (fun _ ↦ false) = 0 := by
    simp [binarySubsetSum]
  simpa only [hz,sub_zero] using ht

theorem norm (K : G → G → ℝ) (u v : G) (s : S) (hs : s = (fun _ ↦ false) → u = v) :
    (𝔼 A, ∑ x, change K u v s A x ^ 2) ≤ 4 * mass K / size := by
  by_cases h : s = (fun _ ↦ false)
  · simp only [change,hs h,sub_self,sq,zero_mul,Finset.sum_const_zero,
      Finset.expect_const Finset.univ_nonempty]
    unfold mass
    positivity
  let F := fun y ↦ ∑ x, K y x ^ 2
  have he (w : G) : (𝔼 A, F (w + binarySubsetSum A s)) = mass K / size := by
    rw [uniform F s h,Fintype.expect_eq_sum_div_card]
    rfl
  calc
    _ ≤ 𝔼 A, (2 * F (u + binarySubsetSum A s) + 2 * F (v + binarySubsetSum A s)) := by
      refine Finset.expect_le_expect fun A _ ↦ ?_
      simp only [F,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      unfold change
      nlinarith [sq_nonneg (K (u + binarySubsetSum A s) x + K (v + binarySubsetSum A s) x)]
    _ = _ := by rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect,he,he]; ring

end

/-! ## Rank on a single set of jointly varied masks and responses -/

section

variable {A G J : Type} [Fintype A] [Fintype G] [Fintype J] [Nonempty G]

theorem sum_bound (v : J → A → G → ℝ) (c : J → ℝ) (f : A → G → ℝ)
    (he : (𝔼 a, 𝔼 x, f a x ^ 2) ≤ 1)
    (hc : ∀ i, c i = 𝔼 a, ∑ x, v i a x * f a x)
    (h : ∀ i j, i ≠ j → ∀ x, (𝔼 a, v i a x * v j a x) = 0)
    {B : ℝ} (hb : ∀ i, (𝔼 a, ∑ x, v i a x ^ 2) ≤ B) (hB : 0 ≤ B) :
    (∑ i, c i ^ 2) ≤ (Fintype.card G : ℝ) * B := by
  have hs := AdditiveColumns.product (fun a x ↦ ∑ i, c i * v i a x) f
  have hp := hs.trans (mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) he)
  rw [combine,expand v c h] at hp
  simp_rw [← hc,← sq] at hp
  by_cases hr : 0 < ∑ i, c i ^ 2
  · apply le_of_mul_le_mul_right _ hr
    rw [← sq,mul_assoc,Finset.mul_sum (a := B)]
    exact hp.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)).trans_eq (mul_comm _ _))
      (Nat.cast_nonneg _))
  exact (not_lt.mp hr).trans (mul_nonneg (Nat.cast_nonneg _) hB)

end

section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
local notation "S" => I → Bool
local notation "Rows" => I → G
local notation "Test" => (I → G) → G → ℝ
local notation "size" => (Fintype.card G : ℝ)

theorem identity (D : Test) (K : G → G → ℝ)
    (hk : ∀ A z, D A z = applyRow K z (D A)) (s : S) (u v : G) :
    profile D s u - profile D s v =
    𝔼 A, ∑ x, change K u v s A x * D A x := by
  rw [profile,profile,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  conv_lhs => rw [hk,hk A (v + _)]
  simp only [applyRow,change,sub_mul,Finset.sum_sub_distrib]

theorem rank_bound (D : Test) (he : (𝔼 A, 𝔼 z, D A z ^ 2) ≤ 1)
    (u v : (S) → G) (h0 : u (fun _ ↦ false) = v (fun _ ↦ false)) :
    (∑ s, (profile D s (u s) - profile D s (v s))^2) ≤ 4 * ((Matrix.of D).rank:ℝ) := by
  obtain ⟨K,hk,h⟩ := NativeSpan.matrix_kernel (Matrix.of D)
  have hl (A : Rows) (z : G) : D A z = applyRow K z (D A) := h A z
  have h₁ (s : S) (hs : s = fun _ ↦ false) : u s = v s := hs ▸ h0
  have hm : 0 ≤ mass K := hk.symm ▸ Nat.cast_nonneg _
  have ht := sum_bound (fun s ↦ change K (u s) (v s) s)
    (fun s ↦ profile D s (u s) - profile D s (v s)) D he
    (fun s ↦ identity D K hl s _ _)
    (fun s t hst ↦ orthogonal K _ _ _ _ s t hst)
    (fun s ↦ norm K _ _ s (h₁ s)) (by positivity)
  rwa [mul_div_cancel₀ _ (by positivity : size ≠ 0),hk] at ht

end

end FormalProof4FHE.LWE.GSWOneCircular.RowResponse
