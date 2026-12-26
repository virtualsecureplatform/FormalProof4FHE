import FormalProof4FHE.LWE.GSWOneCircularOrientationEntropyLimit

/-! # Negligible contribution from coefficients outside the entropy band -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct (coin coin_nonneg coin_sum moment_exact product_mean factor_sq
  energy factor signal)
open Real (log exp)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## Separating the two tails of the coefficient distribution -/

section

variable {n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem penalty_pos (m n : ℕ) (x : ℝ) : 0 < penalty m n x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem typical {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {x : ℝ} (he : penalty m n x < 1) :
    n*center m-40*n*step m ≤ x ∧ x ≤ n*center m+40*n*step m := by
  have hp := (step_bounds hm).1
  have hu : tilt m n (step m) x < 1 := lt_of_le_of_lt
    (le_add_of_nonneg_right (Real.exp_pos _).le) he
  have hl : tilt m n (-step m) x < 1 := lt_of_le_of_lt
    (le_add_of_nonneg_left (Real.exp_pos _).le) he
  rw [tilt,Real.exp_lt_one_iff] at hu hl
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [hu,hl]

theorem split {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : |center m - c| ≤ 2 * step m)
    (n : ℕ) {a p x : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (he : 0 < p → p = exp (-x/2))
    (ho : ¬ Inside c (step m) n a) :
    a*p ≤ exp (-n*step m)*(a^2+p^2) + a * Real.sqrt (p^2 * penalty m n x) := by
  by_cases hx : penalty m n x < 1
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rcases eq_or_lt_of_le hp with h|h
    · rw [← h,mul_zero]; positivity
    obtain ⟨hl,hu⟩ := typical hm n hx
    obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
    have h₁ := mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hc₂ (Nat.cast_nonneg (α := ℝ) n)
    unfold Inside at ho
    rw [not_and_or,not_lt,not_lt] at ho
    rcases ho with hsmall|hbig
    · have hs : a ≤ exp (-n*step m)*p := by
        rw [he h,← Real.exp_add]
        exact hsmall.trans (Real.exp_le_exp.mpr (by linarith only [h₂,hu]))
      refine (mul_le_mul_of_nonneg_right hs hp).trans ?_
      rw [mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le
    have hb : p ≤ exp (-n*step m)*a := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hbig (Real.exp_pos _).le)
      rw [he h,← Real.exp_add,Real.exp_le_exp]
      linarith only [h₁,hl]
    rw [mul_comm a p]
    refine (mul_le_mul_of_nonneg_right hb ha).trans ?_
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le ?_) ha)
  exact le_mul_of_one_le_right (sq_nonneg _) (le_of_not_gt hx)

end

/-! ## A uniform error bound for the omitted coefficients -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

open WalshBand (part cut_bound contrast contrast_sub)

noncomputable def band (c r : ℝ) (f : Fn) : Finset K :=
  Finset.univ.filter fun w ↦ Inside c r n |coefficient f w|

noncomputable def keep (c r : ℝ) (f : Fn) := part f (band c r f)

theorem outside (c r : ℝ) (f : Fn) : f - keep c r f = part f (band c r f)ᶜ := by
  ext s
  rw [Pi.sub_apply,sub_eq_iff_eq_add,keep,part,part,Finset.sum_compl_add_sum,inversion]

theorem omitted (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : |center m - c| ≤ 2 * step m) :
    ‖signal χ T (f - keep c (step m) f)‖ ≤
      2*exp (-n*step m)+Real.sqrt (excess m (χ ∘ T)) := by
  let A (w : K) := |coefficient f w|
  let p (w : K) := ‖factor (χ ∘ T) w‖
  let B (w : K) := p w^2 * penalty m n (info (χ ∘ T) w)
  let e := exp (-n*step m)
  have he : 0 < e := Real.exp_pos _
  have ha : ∑ w, A w^2 ≤ 1 := energy f hf
  have hp : ∑ w, p w^2 = 1 := unit _ (fun i ↦ χ.norm_apply _)
  have hb (w : K) : 0 ≤ B w := mul_nonneg (sq_nonneg _) (penalty_pos _ _ _).le
  have hh : ∑ w, A w * Real.sqrt (B w) ≤ Real.sqrt (excess m (χ ∘ T)) := by
    apply Real.le_sqrt_of_sq_le
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ A (fun w ↦ Real.sqrt (B w))).trans ?_
    simp only [Real.sq_sqrt (hb _)]
    exact mul_le_of_le_one_left (Finset.sum_nonneg (fun w _ ↦ hb w)) ha
  rw [outside]
  refine (cut_bound χ T _ _).trans ?_
  let R (w : K) := e * (A w^2+p w^2) + A w * Real.sqrt (B w)
  have hr (w : K) : 0 ≤ R w := add_nonneg (by positivity)
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ w ∈ (band c (step m) f)ᶜ, R w := by
      refine Finset.sum_le_sum fun w hw ↦ split hm hc n (abs_nonneg _) (norm_nonneg _)
        (amplitude _ w) ?_
      simpa only [band,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] using hw
    _ ≤ ∑ w, R w := Finset.sum_le_univ_sum_of_nonneg fun w ↦ hr w
    _ ≤ _ := by
      simp only [R,Finset.sum_add_distrib,← Finset.mul_sum,hp]
      exact add_le_add (by change e * _ ≤ 2*e; nlinarith only [he,ha]) hh

end

/-! ## Cost of omitting both Walsh tails after averaging -/

section

variable {n : ℕ}
local notation "Fn" => Bits n → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

open WalshBand (contrast contrast_sub)

theorem mean_sqrt (χ : Dual) {m : ℕ} (hm : 2 ≤ m) (ho : m+1 < addOrderOf χ) :
    (𝔼 T : Rows, Real.sqrt (excess m (χ ∘ T))) ≤ 2*exp (-n*step m^2) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  have he (z : Fin n → ℂ) : 0 ≤ excess m z := Finset.sum_nonneg fun w _ ↦
    mul_nonneg (sq_nonneg _) (penalty_pos _ _ _).le
  simp only [Real.sq_sqrt (he _)]
  refine (excess_bound χ hm ho).trans ?_
  rw [mul_pow,sq (exp _),← Real.exp_add]
  refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (by positivity) (by norm_num)
  linarith only [show 0 ≤ (n:ℝ)*step m^2 by positivity]

theorem rate {m u : ℕ} (hm : 2 ≤ m) (hn : m^2*(u+2) ≤ n) :
    4 * exp (-n*step m^2) ≤ (1/2:ℝ)^u := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : exp (-n*step m^2) ≤ exp (-((u+2:ℕ):ℝ)) := by
    rw [Real.exp_le_exp,step,neg_mul,neg_le_neg_iff,one_div,inv_pow,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hn
  have ha : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Real.exp_neg,← one_div,← mul_one ((u+2:ℕ):ℝ),Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) ha _))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [pow_add,one_div,one_div,inv_pow,mul_inv]
  ring

theorem mean (χ : Dual) {m u : ℕ} (hm : 2 ≤ m) (ho : m+1 < addOrderOf χ)
    (hn : m^2*(u+2) ≤ n) {c : ℝ} (hc : |center m - c| ≤ 2 * step m)
    (F : (Rows) → Fn) (hf : ∀ T s, |F T s| ≤ 1) :
    (𝔼 T, ‖signal χ T (F T - keep c (step m) (F T))‖) ≤ (1/2:ℝ)^u := by
  refine (Finset.expect_le_expect (fun T _ ↦ omitted χ T (F T) (hf T) hm hc)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  obtain ⟨hp,hu,_⟩ := step_bounds hm
  have he : exp (-n*step m) ≤ exp (-n*step m^2) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (by nlinarith) (by simp)
  refine le_trans ?_ (rate hm hn)
  linarith only [he,mean_sqrt (n := n) χ hm ho]

local notation "Test" => (Fin n → G) → G → Bits n → ℝ

noncomputable def retained (c r : ℝ) (J : Test) : Test := fun T z ↦ keep c r (J T z)

/-- The cutoff applies to each T and each z separately.
Only the original response J needs to be bounded by one. -/
theorem compare {w h m u : ℕ} (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (hm : 2 ≤ m) (hh : m+1 ≤ 2^h) (hn : m^2*(u+2) ≤ n)
    {c : ℝ} (hc : |center m - c| ≤ 2 * step m) (hf : ∀ T z s, |J T z s| ≤ 1) :
    |contrast D J - contrast D (retained c (step m) J)| ≤ Fintype.card G * (1/2:ℝ)^u := by
  rw [← contrast_sub]
  refine WalshProduct.comparison D hd hg _ (by positivity) ?_
  intro χ ho
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦
    mean χ hm (hh.trans_lt ho) hn hc (fun T ↦ J T z) (fun T ↦ hf T z)

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
