import FormalProof4FHE.LWE.GSWOneCircularPolynomialBatchComparison
import FormalProof4FHE.LWE.GSWOneCircularIntervalAC0Security

/-! # Polynomial-test security bounds at the reusable GSW parameters -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PolynomialGap
open Finset

open Filter
open scoped FormalProof4FHE ENNReal
open Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open MaskCharacter (rows)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover (radiusAt)

/-! ## Exponential decay for repeated block correlations -/

section

theorem half (r : ℕ) (hr : 0 < r) :
    (1 - 1/(r:ℝ)) ^ r ≤ 1/2 := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by positivity
  let x : ℝ := 1/(r:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ 1-x := by
    rw [sub_nonneg,show x = 1/(r:ℝ) from rfl,div_le_iff₀ hr₀,one_mul]
    exact hr₁
  have he : (r:ℝ)*x = 1 := by unfold x; field_simp
  have h₀ : (2:ℝ) ≤ (1+x)^r := by
    have h := one_add_mul_le_pow (show -2 ≤ x by linarith) r
    rw [he] at h
    linarith
  rw [le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hy r)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hy (by positivity)) (by nlinarith)

theorem decay (u a b : ℕ) (ha : 4*(8*u+5)*a ≤ b) :
    MajorityTransfer.factor u ^ b ≤ (1/2:ℝ)^a := by
  have h₀ := CharacterShift.factor_nonneg u
  have h₁ : MajorityTransfer.factor u ≤ 1 :=
    sub_le_self _ (by positivity)
  refine (pow_le_pow_of_le_one h₀ h₁ ha).trans ?_
  rw [pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg h₀ _)
  simpa only [MajorityTransfer.factor,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
    half (4*(8*u+5)) (by positivity)

end

/-! ## Block sizes and power budgets at the unchanged modulus -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "Q" => modulus k
local notation "W" => (K ^ 2)
local notation "m" => (K / 128)
local notation "L" => (K / 2)
local notation "t" => (K ^ 3)

theorem width_le (hk : 80 ≤ k) : 2*m+1 ≤ L := by omega

theorem rows : t*(2*m+1) ≤ K^4 := by
  rw [show K^4 = t*K from pow_succ _ _]
  exact Nat.mul_le_mul_left _ (by omega)

theorem enough : t*(2*m+1)*K ≤ N := by
  change _ ≤ 2*K^5 * 1
  rw [mul_one]
  refine (Nat.mul_le_mul_right _ (rows k)).trans ?_
  rw [← pow_succ]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem budget (hk : 80 ≤ k) : 4*(8*m+5)*(W+k) ≤ t := by
  have h₁ : 4*(8*m+5)*2 ≤ K := by omega
  have h₂ : W+k ≤ 2*W := by nlinarith
  calc
    _ ≤ 4*(8*m+5)*(2*W) := Nat.mul_le_mul_left _ h₂
    _ = 4*(8*m+5)*2*W := by rw [← mul_assoc]
    _ ≤ K*W := Nat.mul_le_mul_right _ h₁
    _ = t := by ring

theorem scaled_factor (hk : 80 ≤ k) : (Q:ℝ)*MajorityTransfer.factor m ^ t ≤ (1/2:ℝ)^k := by
  refine (mul_le_mul_of_nonneg_left (decay _ _ _ (budget k hk)) (Nat.cast_nonneg Q)).trans ?_
  unfold modulus scale
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem large : ∀ᶠ i in atTop, radius i ≤ radiusAt i := by
  filter_upwards [IntervalCover.eventually_ready] with i hi
  unfold radius IntervalCover.radiusAt
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold IntervalCover.Ready scale at *
  have hh : 2*(i+1) ≤ (i+1)^2 := by nlinarith [hi.1]
  omega

end

/-! ## Separating interval error, character decay and the probability of missing a row -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "M" => count k
local notation "Q" => modulus k
local notation "m" => (K / 128)
local notation "L" => (K / 2)
local notation "t" => (K ^ 3)

noncomputable def charge (r : ℕ) :=
  PolynomialBatch.charge Q M m t L r (retries k) K

theorem charge_nonneg (r : ℕ) : 0 ≤ charge k r := PolynomialBatch.charge_nonneg _ _ _ _ _ _ _ _

noncomputable def tail := (1/2:ℝ)^(K-L)

theorem residue {r : ℕ} (hr : radius k ≤ r) :
    ((2^L:ℕ):ℝ)/(2*(r:ℝ)+1) ≤ tail k := by
  have h : (2:ℝ)^K ≤ 2*(r:ℝ)+1 := by
    have h' : (2:ℝ)^K ≤ r := by exact_mod_cast hr
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans ?_
  have he : (2:ℝ)^K = 2^L * 2^(K-L) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [he,tail,div_pow,one_pow]
  apply le_of_eq
  field_simp

theorem upper (hk : 80 ≤ k) {r : ℕ} (hr : radius k ≤ r) :
    charge k r ≤
      (M:ℝ)*(tail k + (2*(1/2:ℝ)^k)) + (M:ℝ)*(1/2:ℝ)^k +
      ((K^4:ℕ):ℝ)*(1/2:ℝ)^k := by
  have he : k ≤ retries k := by
    unfold retries scale
    nlinarith
  have hp : ∀ i : ℕ, k ≤ i → (1/2:ℝ)^i ≤ (1/2:ℝ)^k :=
    fun _ hi ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  unfold charge PolynomialBatch.charge PolynomialBatch.cost Reduction.loss
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (add_le_add (residue k hr)
      (mul_le_mul_of_nonneg_left (hp _ he) (by norm_num))) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (scaled_factor k hk) (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr (rows k)) (hp _ (Nat.le_succ k)) (by positivity) (by positivity)

end

/-! ## Negligibility for both native noise families -/

section

theorem tail_small : negligible (fun i ↦ ENNReal.ofReal (tail i)) := by
  refine SearchFiber.decay_of_square _ (fun i ↦ by unfold tail; positivity) ?_
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro i
  unfold tail
  rw [← pow_mul]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem small {r : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (r i))) := by
  have hh := DiscreteGaussianTail.half_pow_negligible
  have h₀ := scaled rowPolynomial (negligible_ofReal_add tail_small (negligible_ofReal_add hh hh))
  have h₁ := scaled rowPolynomial hh
  have h₂ := scaled ((Polynomial.X+1)^4) hh
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add h₀ h₁) h₂)
  filter_upwards [hr,eventually_ge_atTop 80] with i hi hk
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    rowPolynomial_eval,← two_mul]
  exact ENNReal.ofReal_le_ofReal (upper i hk hi)

theorem original : negligible (fun i ↦ ENNReal.ofReal (charge i (radius i))) :=
  small (Eventually.of_forall fun _ ↦ le_rfl)

theorem interval : negligible (fun i ↦ ENNReal.ofReal (charge i (radiusAt i))) :=
  small large

end

end FormalProof4FHE.LWE.GSWOneCircular.PolynomialGap
