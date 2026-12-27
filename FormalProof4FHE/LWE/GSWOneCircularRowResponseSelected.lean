import FormalProof4FHE.LWE.GSWOneCircularRowResponseRank

/-! # Approximate rank for tests selected by an arbitrary finite hint -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.RowResponse
open LeftoverHash (binarySubsetSum)
open RowAverages (shift profile)
open NativeSpan (applyRow mass)
open AdditiveColumns (combine expand)

/-! ## Convex combinations of different low rank tests -/

section

variable {J : Type} [Fintype J]

theorem jensen (p f : J → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    (∑ j, p j * f j)^2 ≤ ∑ j, p j * (f j)^2 := by
  let a := ∑ j, p j * f j
  have h : 0 ≤ ∑ j, (p j * f j^2 - 2 * a * (p j * f j) + a^2 * p j) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    nlinarith only [mul_nonneg (hp j) (sq_nonneg (f j - a))]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,ht,mul_one] at h
  change 0 ≤ _ - 2 * a * a + a^2 at h
  change a^2 ≤ _
  linarith

end

section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
local notation "S" => I → Bool
local notation "Rows" => I → G
local notation "Test" => (I → G) → G → ℝ

noncomputable def difference (D : Test) (u v : (S) → G) (s : S) :=
  profile D s (u s) - profile D s (v s)

variable {J : Type} [Fintype J]

noncomputable def blend (p : J → ℝ) (B : J → (Test)) (A : Rows) (z : G) :=
  ∑ j, p j * B j A z

theorem mixture (p : J → ℝ) (B : J → (Test)) (u v : (S) → G) (s : S) :
    difference (blend p B) u v s = ∑ j, p j * difference (B j) u v s := by
  simp only [difference,profile,blend,Finset.expect_sum_comm,
    ← Finset.mul_expect,mul_sub,Finset.sum_sub_distrib]

theorem unit (D : Test) (hu : ∀ A z, |D A z| ≤ 1) :
    (𝔼 A, 𝔼 z, D A z ^ 2) ≤ 1 := by
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  exact (sq_le_sq.mpr ((hu A z).trans_eq (abs_one (α := ℝ)).symm)).trans_eq (one_pow _)

theorem convex (p : J → ℝ) (B : J → (Test)) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    {r : ℕ} (hr : ∀ j, (Matrix.of (B j)).rank ≤ r) (hu : ∀ j A z, |B j A z| ≤ 1)
    (u v : (S) → G) (h0 : u (fun _ ↦ false) = v (fun _ ↦ false)) :
    (∑ s, difference (blend p B) u v s ^ 2) ≤ 4 * (r:ℝ) := by
  simp_rw [mixture]
  refine le_trans (Finset.sum_le_sum fun s _ ↦ jensen p
    (fun j ↦ difference (B j) u v s) hp ht) ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [← one_mul (4*(r:ℝ)),← ht,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hp j)
  exact (rank_bound _ (unit _ (hu j)) u v h0).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hr j)) (by norm_num))

end

/-! ## Simultaneous approximation after selecting a test by a short label -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
local notation "S" => I → Bool
local notation "Test" => (I → G) → G → ℝ

theorem profile_le (D E : Test) {η : ℝ} (h : ∀ A z, |D A z - E A z| ≤ η)
    (s : S) (w : G) : |profile D s w - profile E s w| ≤ η := by
  rw [profile,profile,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _ _)

theorem approximate (D : Test) {r : ℕ} {η : ℝ} (h : NativeProtocol.Approx D r η)
    (u v : (S) → G) (h0 : u (fun _ ↦ false) = v (fun _ ↦ false)) :
    ∃ b : (S) → ℝ, (∑ s, b s ^ 2) ≤ 4 * (r:ℝ) ∧
      ∀ s, |difference D u v s| ≤ η + η + |b s| := by
  obtain ⟨J,hJ,p,B,hp,ht,hr,hu,he⟩ := h
  let E := blend p B
  refine ⟨difference E u v,convex p B hp ht hr hu u v h0,fun s ↦ ?_⟩
  refine (abs_sub_le _ (profile E s (u s)) _).trans ?_
  have hx := profile_le D E he s
  have hy := abs_sub_le (profile E s (u s)) (profile E s (v s)) (profile D s (v s))
  rw [abs_sub_comm (profile E s (v s))] at hy
  unfold difference
  linarith [hx (u s),hx (v s)]

theorem selected {J : Type} [Fintype J] (a : (S) → J) (D : J → (Test))
    {r : ℕ} {η : ℝ} (h : ∀ j, NativeProtocol.Approx (D j) r η)
    (u v : (S) → G) (h0 : u (fun _ ↦ false) = v (fun _ ↦ false)) :
    (𝔼 s, |difference (D (a s)) u v s|) ≤
      η + η + Real.sqrt (Fintype.card J * (4 * (r:ℝ) / 2^Fintype.card I)) := by
  choose b hb he using fun j ↦ approximate (D j) (h j) u v h0
  have ht (j : J) : (𝔼 s, b j s ^ 2) ≤ 4 * (r:ℝ) / 2^Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (hb j) (by positivity)
  have hx := HintProfile.select a (fun j s ↦ b j s ^ 2) (fun _ _ ↦ sq_nonneg _) ht
  refine le_trans (b := 𝔼 s, (η + η + |b (a s) s|))
    (Finset.expect_le_expect fun s _ ↦ he _ _) ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  refine (CommonResponse.jensen _).trans ?_
  simpa only [sq_abs] using hx

end

end FormalProof4FHE.LWE.GSWOneCircular.RowResponse
