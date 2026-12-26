import FormalProof4FHE.LWE.GSWOneCircularWalshTreeSecurity

/-! # Matching coefficient magnitudes to the random character -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshMatch

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open WalshBand (band part cut_signal middle contrast retained)

/-! ## Comparing amplitudes at the same frequency -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G
local notation "scaleAt" => (1/2:ℝ)^u

theorem unit_energy (χ : Dual) (T : Rows) :
    (∑ w, ‖factor (χ ∘ T) w‖^2) = 1 := by
  simp only [factor_sq,Function.comp_apply]
  rw [← Fintype.prod_sum (fun i b ↦ coin (χ (T i)) b)]
  simp only [coin_sum (χ.norm_apply _),Finset.prod_const_one]

/-- Both amplitudes must be strictly larger than 2^(-u) times the other.
Zero amplitudes and the boundary values are omitted. -/
def Matched (u : ℕ) (a b : ℝ) : Prop := (1/2:ℝ)^u * a < b ∧ (1/2:ℝ)^u * b < a

theorem unmatched {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ¬Matched u a b) :
    a * b ≤ scaleAt * (a^2 + b^2) := by
  unfold Matched at h
  rw [not_and_or] at h
  rcases h with h|h
  · refine (mul_le_mul_of_nonneg_left (le_of_not_gt h) ha).trans ?_
    rw [mul_left_comm,← sq]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (le_of_not_gt h) hb).trans ?_
  rw [mul_assoc,← sq]
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

noncomputable def aligned (u : ℕ) (z : Fin n → ℂ) (f : Fn) :=
  (band f).filter fun w ↦ Matched u |coefficient f w| ‖factor z w‖

noncomputable def signalAt (u : ℕ) (χ : Dual) (T : Rows) (f : Fn) :=
  signal χ T (part f (aligned u (χ ∘ T) f))

theorem matched_cut (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1) :
    ‖signal χ T (middle f) - signalAt u χ T f‖ ≤ scaleAt + scaleAt := by
  let S := aligned u (χ ∘ T) f
  have hs : S ⊆ band f := Finset.filter_subset _ _
  rw [middle,signalAt,cut_signal,cut_signal,← Finset.sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ w ∈ band f \ S, scaleAt * (|coefficient f w|^2 + ‖factor (χ ∘ T) w‖^2) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact unmatched (abs_nonneg _) (norm_nonneg _) fun he ↦
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1,he⟩)
    _ ≤ ∑ w, scaleAt * (|coefficient f w|^2 + ‖factor (χ ∘ T) w‖^2) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,unit_energy,mul_add,mul_one]
      exact add_le_add (mul_le_of_le_one_right (by positivity) (energy f hf)) le_rfl

end

/-! ## A signed average of character-dependent partial expansions -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Test" => (Fin n → G) → G → Bits n → ℝ
local notation "scaleAt" => (1/2:ℝ)^u
local notation "Terms" => (AddChar G ℂ) → (Fin n → G) → G → ℂ

noncomputable def blend (D : G → G) (A : Terms) : ℝ :=
  (𝔼 T, 𝔼 z, ∑ χ, WalshProduct.multiplier D χ * χ (-z) * A χ T z).re

theorem blend_sub (D : G → G) (A B : Terms) :
    blend D A - blend D B = blend D (A-B) := by
  simp only [blend,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,Finset.expect_sub_distrib,
    Complex.sub_re]

theorem blend_le (D : G → G) (A : Terms) {ε : ℝ} (hp : 0 ≤ ε)
    (hs : ∀ χ : Dual, WalshProduct.multiplier D χ ≠ 0 → (𝔼 T, 𝔼 z, ‖A χ T z‖) ≤ ε) :
    |blend D A| ≤ Fintype.card G * ε := by
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_mean _).trans ((Finset.expect_le_expect
    (fun _ _ ↦ (norm_mean _).trans (Finset.expect_le_expect
      (fun _ _ ↦ norm_sum_le _ _)))).trans ?_)
  simp only [Finset.expect_sum_comm,norm_mul,AddChar.norm_apply,mul_one,← Finset.mul_expect]
  rw [← AddChar.card_eq (α := G),← Finset.card_univ,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun χ _ ↦ ?_)
  by_cases h : WalshProduct.multiplier D χ = 0
  · simpa only [h,norm_zero,zero_mul] using hp
  exact (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ norm_nonneg _) (multiplier_le D χ)).trans (hs χ h)

noncomputable def piece (u : ℕ) (J : Test) : Terms :=
  fun χ T z ↦ signalAt u χ T (J T z)

noncomputable def partialMean (u : ℕ) (D : G → G) (J : Test) :=
  blend D (piece u J)

theorem comparison (D : G → G) (J : Test) (hf : ∀ T z s, |J T z s| ≤ 1) :
    |contrast D (retained J) - partialMean u D J| ≤
      Fintype.card G * (scaleAt + scaleAt) := by
  let A : Terms := fun χ T z ↦ signal χ T (middle (J T z))
  have he : contrast D (retained J) = blend D A := by
    have h := congrArg Complex.re (expand D (retained J))
    rw [Complex.ofReal_re] at h
    exact h
  rw [he,partialMean,blend_sub]
  refine blend_le D _ (by positivity) ?_
  exact fun χ _ ↦ Finset.expect_le Finset.univ_nonempty fun T _ ↦
    Finset.expect_le Finset.univ_nonempty fun z _ ↦ matched_cut χ T (J T z) (hf T z)

end

/-! ## A sufficient bound on the probability of matching amplitudes -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ
local notation "scaleAt" => (1/2:ℝ)^u

/-- Probability, under the product distribution of a character, of
hitting an intermediate frequency whose magnitude matches that character. -/
noncomputable def probability (u : ℕ) (χ : Dual) (T : Rows) (f : Fn) :=
  ∑ w ∈ aligned u (χ ∘ T) f, ∏ i, coin (χ (T i)) (w i)

omit [Fintype G] in
theorem probability_bound (χ : Dual) (T : Rows) (f : Fn) (hf : ∀ s, |f s| ≤ 1) :
    ‖signalAt u χ T f‖^2 ≤ probability u χ T f := by
  refine (WalshBand.cut_square χ T f hf _).trans_eq ?_
  simp only [factor_sq,Function.comp_apply,probability]

def Rare (u h : ℕ) (J : Test) : Prop :=
  ∀ χ : Dual, 2^h < addOrderOf χ →
    (𝔼 T, 𝔼 z, probability u χ T (J T z)) ≤ ((1/2:ℝ)^u)^2

theorem rare_bound {w : ℕ} (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^w : ℕ) • x = 0) (J : Test)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hr : Rare u h J) :
    |partialMean u D J| ≤ Fintype.card G * scaleAt := by
  refine blend_le _ _ (by positivity) ?_
  intro χ hx
  have ho := high_order hg (fun hh ↦ hx (vanishes D hd χ hh))
  apply le_of_sq_le_sq _ (by positivity)
  refine (NativeCube.mean_power 1 _).trans (le_trans ?_ (hr χ ho))
  refine Finset.expect_le_expect fun T _ ↦ (NativeCube.mean_power 1 _).trans ?_
  exact Finset.expect_le_expect fun z _ ↦ probability_bound χ T (J T z) (hf T z)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshMatch
