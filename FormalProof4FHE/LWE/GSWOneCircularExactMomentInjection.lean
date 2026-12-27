import FormalProof4FHE.LWE.GSWOneCircularLevelExactBound
import FormalProof4FHE.LWE.GSWOneCircularNativeSparseSecurity

/-! # High moments on arbitrary injective encodings -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactMoment
open Prediction NativeLevel NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)

/-! ## High moments with a unit Hamming level bound -/

section

variable {n r m a k b g : ℕ} {δ : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "M" => 2^r

theorem estimate (fit : Fit m a δ) (hr : (16*2^(a+10))^2 ≤ m) :
    Estimate m a δ 1 where
  toFit := fit
  nonneg := zero_le_one
  level := by
    intro J _ hs p hp c
    subst m
    exact LevelExact.level fit.lower fit.upper fit.pos fit.eq hr hp c

theorem fits (hr : (16*2^(a+10))^2 ≤ m) : Fit m a ((a:ℝ)/m) := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hr
  have hp : 0 < (m:ℝ) := by positivity
  have he : (a:ℝ) / m * m = a := div_mul_cancel₀ _ hp.ne'
  have ha := (LevelExact.exponent hm he hr).1
  refine ⟨hm,by positivity,by linarith [Nat.cast_nonneg (α := ℝ) a],he,Or.inr ?_⟩
  exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a 10))) _) hr

theorem unit_estimate (hr : (16*2^(a+10))^2 ≤ m) :
    Estimate m a ((a:ℝ)/m) 1 := estimate (fits hr) hr

theorem moment (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers r G) (R : Bits n → Prop)
    (f : Bits n → G → ℝ) (hf : ∀ x z, |f x z| ≤ 1)
    (hb : ∀ x, Balanced r (f x)) (hs : ∀ x, ¬ R x → ∀ z, f x z = 0) :
    (𝔼 T : Rows, (𝔼 x, f x (-binarySubsetSum T x)) ^ M) ≤
      K^(M-1) * ((1/(2:ℝ)^a)^n * (density R)^(M-a)) :=
  NativeSparse.moment_bound (unit_estimate hr) hG R f hf hb hs

theorem random_pass (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hp : b + M*(2*g+k) ≤ a*n)
    {P : (Rows) → Bits n → ℝ} (h : NativeSparse.Random a b P) : NativeRows.Pass r k P :=
  NativeSparse.random_pass_bound (c := 0) (δ := (a:ℝ)/M) ht
    (by simpa using unit_estimate hr) hG hg (by simpa using hp) h

end

/-! ## A moment bound for every injective encoding of uniform bits -/

section

variable {n r m a k b g : ℕ} {δ : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "M" => 2^r

variable {u : ℕ} {ι : Bits u → Bits n}
local notation "d" => ((2:ℝ)^u / 2^n)

theorem image_mean (hi : Function.Injective ι) (F : Bits n → ℝ) :
    (𝔼 x, flag (x ∈ Set.range ι) * F x) = d * (𝔼 y, F (ι y)) := by
  have he := Fintype.sum_of_injective ι hi (fun y ↦ F (ι y))
    (fun x ↦ flag (x ∈ Set.range ι) * F x)
    (fun x hx ↦ by simp [flag,hx]) (fun y ↦ by simp [flag])
  simp only [Fintype.expect_eq_sum_div_card,Bits,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← he]
  field_simp

theorem density_image (hi : Function.Injective ι) :
    density (fun x ↦ x ∈ Set.range ι) = d := by
  simpa only [density,mul_one,Finset.expect_const Finset.univ_nonempty] using
    image_mean hi (fun _ ↦ 1)

theorem normalize (ha : a ≤ m) :
    (1/(2:ℝ)^a)^n * d^(m-a) = d^m * (1/(2:ℝ)^a)^u := by
  have he : d^m = d^(m-a) * d^a := by rw [← pow_add,Nat.sub_add_cancel ha]
  rw [he,mul_assoc,mul_comm _ (d^(m-a))]
  have hu : ((2:ℝ)^u)^a = (2^a)^u := by rw [← pow_mul,mul_comm,pow_mul]
  have hn : ((2:ℝ)^n)^a = (2^a)^n := by rw [← pow_mul,mul_comm,pow_mul]
  rw [div_pow (2^u:ℝ) _ a,hu,hn,div_pow 1 _ n,div_pow 1 _ u,one_pow,one_pow]
  field_simp

theorem injection (hr : (16*2^(a+10))^2 ≤ M) (hG : Covers r G) (hi : Function.Injective ι)
    (f : Bits u → G → ℝ) (hf : ∀ x z, |f x z| ≤ 1)
    (hb : ∀ x, Balanced r (f x)) :
    (𝔼 T : Rows, (𝔼 x, f x (-binarySubsetSum T (ι x))) ^ M) ≤
      K^(M-1) * (1/(2:ℝ)^a)^u := by
  let R := fun x ↦ x ∈ Set.range ι
  let F := fun x z ↦ flag (R x) * f (Function.invFun ι x) z
  have he (T : Rows) : (𝔼 x, F x (-binarySubsetSum T x)) =
      d * (𝔼 y, f y (-binarySubsetSum T (ι y))) := by
    have hu := image_mean hi (fun x ↦ f (Function.invFun ι x) (-binarySubsetSum T x))
    simpa only [Function.leftInverse_invFun hi _] using hu
  have hf' (x z) : |F x z| ≤ 1 := by
    unfold F
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _)).trans (NativeSparse.flag_bound _)
  have hb' (x) : Balanced r (F x) := by
    intro z
    simp only [F,← Finset.mul_expect,hb _ z,mul_zero]
  have ht := moment hr hG R F hf' hb' (fun x hx _ ↦ by simp [F,flag,hx])
  have hd : density R = d := density_image hi
  simp only [he,mul_pow (d),← Finset.mul_expect,hd] at ht
  rw [normalize (fits hr).le,mul_left_comm _ (d^M)] at ht
  exact le_of_mul_le_mul_left ht (by positivity : 0 < d^M)

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactMoment
