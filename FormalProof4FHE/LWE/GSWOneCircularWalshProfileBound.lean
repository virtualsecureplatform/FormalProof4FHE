import FormalProof4FHE.LWE.GSWOneCircularWalshProfileProduct

/-! # Common bounds on individual Walsh amplitudes -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProfile

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open WalshBand (band part cut_bound oneNorm oneNorm_mean middle contrast retained)

/-! ## A common profile for intermediate Walsh magnitudes -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Fn" => Bits n → ℝ
local notation "Rows" => Fin n → G
local notation "scaleAt" => (1/2:ℝ)^u
local notation "Block" => Finset (Fin n)

open WalshMatch (aligned signalAt)

/-- The profile controls only the intermediate coefficients. -/
def Covers (p f : Fn) := ∀ w ∈ band f, |coefficient f w| ≤ p w

def Budget (u : ℕ) (I : Block) (p : Fn) :=
  (∑ w, p w ^ 2) * (41/48:ℝ)^I.card ≤ ((1/2:ℝ)^u)^2

omit [Fintype G] in
theorem pointwise (χ : Dual) (T : Rows) {p f : Fn}
    (hp : ∀ w, 0 ≤ p w) (hf : Covers p f) :
    ‖signalAt u χ T f‖ ≤ ∑ w, p w * ‖factor (χ ∘ T) w‖ := by
  refine (cut_bound χ T f _).trans ?_
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
    (s := aligned u (χ ∘ T) f) (fun w ↦ mul_nonneg (hp w) (norm_nonneg _)))
  exact Finset.sum_le_sum fun w hw ↦
    mul_le_mul_of_nonneg_right (hf w (Finset.mem_filter.mp hw).1) (norm_nonneg _)

theorem conditional (χ : Dual) (ho : 2 < addOrderOf χ) (hn : ∃ y, χ y = -1)
    (T : Rows) (I : Block) (F : (Fin n → G) → Fn)
    {p : Fn} (hp : ∀ w, 0 ≤ p w) (hb : Budget u I p)
    (hf : ∀ U, Covers p (F (refresh I U T))) :
    (𝔼 U, ‖signalAt u χ (refresh I U T) (F (refresh I U T))‖) ≤ scaleAt := by
  refine (Finset.expect_le_expect fun U _ ↦ pointwise χ _ hp (hf U)).trans ?_
  simp only [Finset.expect_sum_comm,← Finset.mul_expect]
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (mean_square χ ho hn T I)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hb

/-- Changing rows in the selected set keeps that set unchanged. -/
def Stable (A : (Fin n → G) → Block) :=
  ∀ T U, (∀ i ∉ A T, U i = T i) → A U = A T

theorem resample {A : (Fin n → G) → Block} (ha : Stable A) (f : (Fin n → G) → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 U, f (refresh (A T) U T) := by
  have he (U : Rows) : (𝔼 T, f (refresh (A T) U T)) = 𝔼 T, f T := by
    let g := fun T ↦ refresh (A T) U T
    have hi : Function.Involutive g := by
      intro T
      change refresh (A (g T)) U (g T) = T
      rw [ha T (g T) (unchanged _ _ _)]
      exact twice _ _ _
    exact Fintype.expect_equiv hi.toPerm _ _ (fun T ↦ rfl)
  rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Testing after a block is chosen from the public information -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Test" => (Fin n → G) → G → Bits n → ℝ
local notation "scaleAt" => (1/2:ℝ)^u
local notation "Block" => Finset (Fin n)

open WalshMatch (partialMean piece blend_le signalAt)

/-- For a fixed report the public data select a block. When its
rows vary, one common profile covers all the resulting responses. -/
def Controlled (u : ℕ) (F : (Fin n → G) → Fn) :=
  ∃ A : (Fin n → G) → Block, Stable A ∧ ∀ T, ∃ p : Fn, (∀ w, 0 ≤ p w) ∧
    Budget u (A T) p ∧ ∀ U, (∀ i ∉ A T, U i = T i) → Covers p (F U)

theorem rows (χ : Dual) (ho : 2 < addOrderOf χ) (hn : ∃ y, χ y = -1)
    (F : (Fin n → G) → Fn) (hc : Controlled u F) :
    (𝔼 T, ‖signalAt u χ T (F T)‖) ≤ scaleAt := by
  obtain ⟨A,ha,hh⟩ := hc
  rw [resample ha]
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_
  obtain ⟨p,hp,hb,hf⟩ := hh T
  exact conditional χ ho hn T (A T) F hp hb fun U ↦ hf _ (unchanged _ _ _)

theorem comparison {m : ℕ} (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^m : ℕ) • x = 0) (hh : 2 ≤ 2^h)
    (J : Test) (hj : ∀ z, Controlled u (fun T ↦ J T z)) :
    |partialMean u D J| ≤ Fintype.card G * scaleAt := by
  refine blend_le D (piece u J) (by positivity) ?_
  intro χ hn
  have ho := hh.trans_lt (high_order hg (fun hx ↦ hn (vanishes D hd χ hx)))
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦
    rows χ ho (symmetry hg χ ho) (fun T ↦ J T z) (hj z)

theorem covers_shift {p f : Fn} (hp : Covers p f) (b : K) :
    Covers p (fun s ↦ f (combine b s)) := by
  intro w hw
  rw [WalshBand.translate] at hw
  rw [WalshBand.absolute_shift]
  exact hp w hw

end

/-! ## A menu of envelopes with arbitrary sign choices -/

section

variable {n h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "scaleAt" => (1/2:ℝ)^u
local notation "Block" => Finset (Fin n)

theorem rate {a l : ℕ} (hl : 5*(a+2*u) ≤ l) :
    (2:ℝ)^a * (41/48:ℝ)^l ≤ scaleAt^2 := by
  have h : (41/48:ℝ)^5 ≤ 1/2 := by norm_num
  calc
    _ ≤ (2:ℝ)^a * (41/48:ℝ)^(5*(a+2*u)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl)
        (by positivity)
    _ ≤ (2:ℝ)^a * (1/2:ℝ)^(a+2*u) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = _ := by
      rw [pow_add,← mul_assoc,← mul_pow,mul_comm 2 u,pow_mul]
      norm_num

def Majorized {J : Type} (g : J → Fn) (f : Fn) :=
  ∀ w ∈ band f, ∃ j, |coefficient f w| ≤ |coefficient (g j) w|

noncomputable def envelopeOf {J : Type} [Fintype J] (g : J → Fn) (w : K) :=
  Real.sqrt (∑ j, |coefficient (g j) w|^2)

theorem envelope_sq {J : Type} [Fintype J] (g : J → Fn) (w : K) :
    envelopeOf g w ^ 2 = ∑ j, |coefficient (g j) w|^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem envelope_covers {J : Type} [Fintype J] (g : J → Fn) (f : Fn) (h : Majorized g f) :
    Covers (envelopeOf g) f := by
  intro w hw
  obtain ⟨j,hj⟩ := h w hw
  refine hj.trans (le_of_sq_le_sq ?_ (Real.sqrt_nonneg _))
  rw [envelope_sq]
  exact Finset.single_le_sum (f := fun i ↦ |coefficient (g i) w|^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

theorem envelope_budget {a : ℕ} {J : Type} [Fintype J] (I : Block) (g : J → Fn)
    (hg : ∀ j s, |g j s| ≤ 1) (hj : Fintype.card J ≤ 2^a)
    (hi : 5*(a+2*u) ≤ I.card) : Budget u I (envelopeOf g) := by
  have he : (∑ w, envelopeOf g w ^ 2) ≤ (2:ℝ)^a := by
    simp only [envelope_sq]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ ↦ energy _ (hg i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast hj
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (rate hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProfile
