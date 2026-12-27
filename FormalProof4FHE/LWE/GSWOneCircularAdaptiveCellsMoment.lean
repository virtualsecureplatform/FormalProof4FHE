import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCellsReports

/-! # High moments outside the small report classes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCells
open Prediction NativeLevel NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open NativeSparse (flag_bound)

section

variable {n r m a k b g : ℕ} {δ : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "M" => 2^r

variable {u v : ℕ} {I : Type} [Fintype I]
local notation "X" => Bits n
local notation "Menu" => I → Bits n → Bits n → Prop
local notation "θ" => ((2:ℝ)^u / 2^n)
local notation "Fn" => Bits n → G → ℝ
local notation "S" => (Fin n → G) → Bits n → ℝ
local notation "W" => K^(M-1) * (1/(2:ℝ)^a)^u

theorem inflate (ha : a ≤ m) {x : ℝ} (hx : θ ≤ x) :
    (1/(2:ℝ)^a)^n * x^(m-a) ≤ x^m * (1/(2:ℝ)^a)^u := by
  have he : (1/(2:ℝ)^a)^n = θ^a * (1/(2:ℝ)^a)^u := by
    simpa only [Nat.sub_self,pow_zero,mul_one] using
      ExactMoment.normalize (n := n) (u := u) (le_refl a)
  have hn : 0 ≤ x := le_trans (by positivity) hx
  rw [he,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx a)
    (pow_nonneg hn (m-a))).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le ha]

theorem one_cell (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers r G)
    (f : Fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x)) (C : X → Prop) :
    (𝔼 T : Rows, (retained θ C (fun x ↦ f x (-binarySubsetSum T x))) ^ M) ≤ W := by
  by_cases h : density C < θ
  · simp only [retained,ite_eq_left h,zero_pow (by positivity : (M : ℕ) ≠ 0),
      Finset.expect_const_zero]
    positivity
  have hl := le_of_not_gt h
  have hp : 0 < density C := lt_of_lt_of_le (by positivity) hl
  let H := fun x z ↦ flag (C x) * f x z
  have hH (x z) : |H x z| ≤ 1 := by
    unfold H
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _)).trans (flag_bound _)
  have hB (x) : Balanced r (H x) := by
    intro z
    simp only [H,← Finset.mul_expect,hb x z,mul_zero]
  have hu := ExactMoment.moment hr hG C H hH hB (fun x hx _ ↦ by simp [H,flag,hx])
  have he (y : ℝ) : |y|^M = y^M := by
    rw [← Nat.succ_pred_eq_of_pos ht,pow_succ',pow_mul,pow_mul,sq_abs]
  simp only [retained,ite_eq_right h,average,he,div_pow]
  simp only [div_eq_mul_inv _ (density C ^ M),← Finset.expect_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  refine hu.trans ((mul_le_mul_of_nonneg_left (inflate (ExactMoment.fits hr).le hl)
    (by positivity)).trans_eq ?_)
  ring

theorem restricted_mean (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers r G)
    (C : Menu) (J : S) (h : ∀ T, Dominated C v (J T))
    (f : Fn) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced r (f x)) :
    (𝔼 T : Rows, max 0 ((𝔼 x, f x (-binarySubsetSum T x) * J T x) - 2^v * θ)) ^ M ≤
      (Fintype.card I : ℝ) * W := by
  refine (NativeCube.mean_power _ _).trans ((Finset.expect_le_expect fun T _ ↦
    excess (by positivity : 0 ≤ θ) (fun x ↦ hf x (-binarySubsetSum T x)) (h T) r).trans ?_)
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ : I, W := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ one_cell ht hr hG f hf hb (C i x)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem rare (h : g + v + u + k ≤ n) :
    (2:ℝ)^g * (2^v * θ) ≤ (1/2:ℝ)^k := by
  rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,← pow_add,← pow_add,
    div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem pass (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hc : Fintype.card I ≤ 2^b)
    (h₁ : g+v+u+(k+1) ≤ n) (h₂ : b + M*(2*g+(k+1)) ≤ a*u)
    (C : Menu) (J : S) (h : ∀ T, Dominated C v (J T)) : NativeRows.Pass r k J := by
  intro f hf hb
  let F := fun (T : Rows) ↦ 𝔼 x, f x (-binarySubsetSum T x) * J T x
  let L := fun T ↦ max 0 (F T - 2^v * θ)
  have hu : K * (𝔼 T, L T) ≤ (1/2:ℝ)^(k+1) := by
    apply le_of_pow_le_pow_left₀ (by positivity : (M : ℕ) ≠ 0) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (restricted_mean (u := u) ht hr hG C J h f hf hb)
      (by positivity : 0 ≤ K^M)).trans ?_
    rw [hg,Nat.cast_pow,Nat.cast_ofNat]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (Fintype.card I : ℝ) ≤ 2^b)
        (by positivity)) (by positivity)) ?_
    simpa only [pow_zero] using NativeSparse.small_bound (b := b) (c := 0)
      (n := u) (a := a) (g := g) (k := k+1) (m := M) (by simpa using h₂)
  have he : (𝔼 T, F T) ≤ (𝔼 T, L T) + 2^v * θ := by
    rw [← Finset.expect_const (ι := Rows) Finset.univ_nonempty (2^v * θ),
      ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun T _ ↦ sub_le_iff_le_add.mp (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K)).trans ?_
  rw [mul_add]
  have hv : K * (2^v * θ) ≤ (1/2:ℝ)^(k+1) := by
    rw [hg,Nat.cast_pow,Nat.cast_ofNat]
    exact rare h₁
  refine (add_le_add hu hv).trans_eq ?_
  rw [pow_succ]; ring

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCells
