import FormalProof4FHE.LWE.GSWOneCircularSelectiveWaveComparison

/-! # Walsh estimates with one shared noise draw -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NoisyWave
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Finset
open MaskWave
open WaveEnergy
open ResponseWave
open BoundedMoment

section

variable {q n m w : ℕ} [NeZero q]
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Body" => (Fin m → ZMod q)
local notation "Rows" => Finset (Fin n)
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## Averaging a mask coefficient over a common error draw -/

variable {ι κ : Type} [Fintype ι]

theorem compare (μ : ProbComp ι) {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    expectation μ f ≤ expectation μ g :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

theorem factor (μ : ProbComp ι) (b : ℝ) (f : ι → ℝ) :
    expectation μ (fun i ↦ b*f i) = b*expectation μ f := by
  unfold expectation
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem exchange (μ : ProbComp ι) (S : Finset κ) (f : ι → κ → ℝ) :
    expectation μ (fun i ↦ 𝔼 j ∈ S, f i j) = 𝔼 j ∈ S, expectation μ fun i ↦ f i j := by
  simp only [expectation,mul_expect]
  simp only [Finset.expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]
theorem mean_sq (μ : ProbComp ι) (f : ι → ℝ) :
    (expectation μ f)^2 ≤ expectation μ fun i ↦ (f i)^2 := by
  let b := expectation μ f
  have h := compare μ (f := fun _ ↦ 0) (g := fun i ↦ (f i)^2 - (2*b)*f i + b^2)
    (fun i ↦ by nlinarith [sq_nonneg (f i - b)])
  rw [expectation_const,expectation_add,SquaredBias.expectation_sub,
    expectation_const,factor] at h
  dsimp only [b] at h
  nlinarith

/-- Add the error to the response before evaluating the test. -/
noncomputable def smear (μ : ProbComp Body) (F : Fn) (X : Raw) : ℝ :=
  expectation μ fun y ↦ moved F y X

theorem bounded (μ : ProbComp Body) {F : Fn} (hf : Bounded F) : Bounded (smear μ F) := by
  intro X
  have h : ∀ y, |moved F y X| ≤ 1 := fun _ ↦ hf _
  have hs := NativeAux.abs_average μ (fun y ↦ moved F y X) (fun _ ↦ 0)
  simp only [expectation_const,sub_zero] at hs
  exact hs.trans ((compare μ h).trans_eq (expectation_const μ 1))

theorem move (μ : ProbComp Body) (F : Fn) (v : Body) :
    moved (smear μ F) v = smear μ (moved F v) := by
  funext X
  simp only [smear,moved,add_right_comm X.2 v]

theorem corr_eq (μ : ProbComp Body) (T : Rows) (j : Pos) (t : ℕ) (s : K) (F : Fn) (X : Raw) :
    corr T j t s (smear μ F) X = expectation μ fun e ↦ corr T j t s (moved F e) X := by
  simp only [corr,smear,exchange,factor]

theorem mass_le (μ : ProbComp Body) (z : Shift) (T : Rows) (j : Pos) (t : ℕ) (F : Fn) :
    mass z T j t (smear μ F) ≤ expectation μ (fun e ↦ mass z T j t (moved F e)) := by
  simp only [mass,exchange,corr_eq]
  refine expect_le_expect fun s _ ↦ expect_le_expect fun A _ ↦ ?_
  simpa only [expectation_const,sub_zero] using NativeAux.abs_average μ
    (fun e ↦ corr T j t s (moved F e) (emit z s A)) (fun _ ↦ 0)

/-! ## Charging the deviation of two evaluations on the same noisy key -/

theorem second (μ : ProbComp Body) (z : Shift) (T : Rows) (j : Pos) (t : ℕ) (F : Fn) :
    (expectation μ (fun e ↦ mass z T j t (moved F e)))^2 ≤
      𝔼 U ∈ T.powerset, 𝔼 V ∈ T.powerset, 𝔼 s, 𝔼 A,
        wave s U * wave s V * smear μ (cross j t F U V) (emit z s A) := by
  refine (mean_sq μ _).trans ?_
  refine le_trans (compare μ fun e ↦
    (square_mean _).trans (expect_le_expect (fun s _ ↦ square_mean _))) ?_
  have he (U V : Rows) (X : Raw) :
      expectation μ (fun e ↦ cross j t (moved F e) U V X) =
      smear μ (cross j t F U V) X := rfl
  simp only [corr_square,exchange,factor,he,expect_comm univ T.powerset]
  exact le_rfl

/-- Both evaluations in the product use the same error draw.
Only their conditional mean, after drawing that error, needs a bound. -/
theorem estimate (μ : ProbComp Body) {z : Shift} {T : Rows} {j : Pos} {t d : ℕ} {F : Fn}
    (hf : Bounded F) (hd : d ≤ T.card) {ε : ℝ}
    (h : ∀ U ∈ T.powerset, ∀ V ∈ T.powerset,
      deviation z (smear μ (cross j t F U V)) ≤ ε) :
    expectation μ (fun e ↦ mass z T j t (moved F e)) ≤ Real.sqrt (ε + (1/2:ℝ)^d) := by
  apply Real.le_sqrt_of_sq_le
  refine (second μ z T j t F).trans ?_
  refine expect_le (powerset_nonempty T) fun U hu ↦ ?_
  refine le_trans ?_ (add_le_add (le_refl ε)
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hd))
  rw [← diagonal T U hu,← expect_const (powerset_nonempty T) ε,← expect_add_distrib]
  refine expect_le_expect fun V hv ↦ ?_
  exact (mean_product z U V _ (bounded μ (hf.cross_bound j t U V))).trans
    (add_le_add (h U hu V hv) le_rfl)

theorem cost (μ : ProbComp Body) {z : Shift} {T : Rows} {j : Pos} {t : ℕ} {F : Fn}
    {P : Finset (Fn)} (hp : Covers T j t P F) {r : ℕ} (hr : P.card ≤ r) {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ G ∈ P, expectation μ (fun e ↦ mass z T j t (moved G e)) ≤ ε) :
    mass z T j t (smear μ F) ≤ r * ε := by
  have hm (e : Body) : mass z T j t (moved F e) ≤
      ∑ G ∈ P, mass z T j t (moved G e) := by
    simp only [mass,← WaveEnergy.expect_sum]
    refine expect_le_expect fun s _ ↦ expect_le_expect fun A _ ↦ ?_
    let X := emit z s A
    obtain ⟨G,hG,hc⟩ := hp (X.1,X.2+e)
    have hh : corr T j t s (moved F e) X = corr T j t s (moved G e) X :=
      expect_congr rfl fun U hU ↦ congrArg (_ * ·) (hc U hU)
    dsimp only [X] at hh
    rw [hh]
    exact single_le_sum (f := fun H ↦ |corr T j t s (moved H e) (emit z s A)|)
      (fun _ _ ↦ abs_nonneg _) hG
  refine (mass_le _ _ _ _ _ _).trans ((compare μ hm).trans ?_)
  unfold expectation at h ⊢
  simp only [mul_sum]
  rw [sum_comm]
  have hh := sum_le_card_nsmul P _ _ h
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) he)

end

end FormalProof4FHE.LWE.GSWOneCircular.NoisyWave
