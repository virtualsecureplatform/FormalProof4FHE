import FormalProof4FHE.LWE.GSWOneCircularNativeHalfFamily

/-! # Parity correlation after random restrictions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativeHalf (after applyStep halve roll)
open BooleanRestriction (Short Formula Average bitValue Tape sample)

/-! ## Decision trees and correlation with parity -/

section

variable {n u d m t L : ℕ}
local notation "Fn" => Bits n → Bool
local notation "SetN" => Finset (Fin n)

def toggle (i : Fin n) (x : Bits n) := Function.update x i (!(x i))

@[simp]
theorem toggle_at (i : Fin n) (x : Bits n) : toggle i x i = !(x i) := by
  simp [toggle]

theorem toggle_ne {i j : Fin n} (h : j ≠ i) (x : Bits n) : toggle i x j = x j :=
  Function.update_of_ne h _ _

theorem toggle_inv (i : Fin n) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [toggle_ne h,toggle_ne h]

def Alternates (σ : Bits n → ℝ) (S : SetN) :=
  ∀ i ∉ S, ∀ x, σ (toggle i x) = -σ x

def Sign (σ : Bits n → ℝ) := (∀ x, |σ x| ≤ 1) ∧ Alternates σ ∅

def Corr (ε : ℝ) (f : Bits n → ℝ) :=
  ∀ σ, Sign σ → |𝔼 x, σ x * f x| ≤ ε

theorem mask_alternates {σ : Bits n → ℝ} {S : SetN} (h : Alternates σ S)
    (i : Fin n) (b : Bool) :
    Alternates (fun x ↦ if x i = b then σ x else 0) (insert i S) := by
  intro j hj x
  simp only [Finset.mem_insert,not_or] at hj
  dsimp only
  rw [toggle_ne (Ne.symm hj.1),h j hj.2]
  split <;> simp

theorem cancel {σ : Bits n → ℝ} {S : SetN} (h : Alternates σ S)
    (hs : S.card < n) : (𝔼 x, σ x) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
    by_contra! he
    rw [show S = Finset.univ from Finset.eq_univ_of_forall he] at hs
    simp at hs
  have he : (𝔼 x, σ x) = 𝔼 x, -σ x := by
    apply Fintype.expect_equiv ((toggle_inv i).toPerm _)
    intro x
    change σ x = -σ (toggle i x)
    rw [h i hi,neg_neg]
  rw [Finset.expect_neg_distrib] at he
  linarith

theorem short_cancel {f : Fn} (hf : Short t f) {σ : Bits n → ℝ} {S : SetN}
    (h : Alternates σ S) (hs : t + S.card ≤ n) : (𝔼 x, σ x * bitValue (f x)) = 0 := by
  induction hf generalizing σ S with
  | leaf t b => rw [← Finset.expect_mul,cancel h (by omega),zero_mul]
  | @branch t i f g _ _ ih jh =>
    have hh : t + (insert i S).card ≤ n := by
      have := Finset.card_insert_le i S
      omega
    have he (x : Bits n) :
        σ x * bitValue (if x i then f x else g x) =
        (if x i = true then σ x else 0) * bitValue (f x) +
        (if x i = false then σ x else 0) * bitValue (g x) := by cases x i <;> simp
    simp only [he,Finset.expect_add_distrib,ih (mask_alternates h i true) hh,
      jh (mask_alternates h i false) hh,add_zero]

theorem miss_bound {σ : Bits n → ℝ} (h : Sign σ) (f : Fn) :
    |𝔼 x, σ x * bitValue (f x)| ≤ BooleanRestriction.miss n f := by
  unfold BooleanRestriction.miss
  split
  next hf => rw [short_cancel hf h.2 (by simp),abs_zero]
  · refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_mul (h.1 x) (BooleanRestriction.value_abs _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)

theorem Corr.mix {I : Type} [Fintype I] (p : I → ℝ) (f : I → Bits n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) {ε : ℝ} (hf : ∀ i, Corr ε (f i)) :
    Corr ε (fun x ↦ ∑ i, p i * f i x) := by
  intro σ hs
  simp only [Finset.mul_sum,mul_left_comm (σ _) (p _),Finset.expect_sum_comm,← Finset.mul_expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hf i σ hs) (hp i)
    _ = ε := by rw [← Finset.sum_mul,ht,one_mul]

theorem Corr.mean {I : Type} [Fintype I] [Nonempty I] {ε : ℝ} (f : I → Bits n → ℝ)
    (hf : ∀ i, Corr ε (f i)) : Corr ε (fun x ↦ 𝔼 i, f i x) := by
  intro σ hs
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun i _ ↦ hf i σ hs)

end

/-! ## Single-coordinate flips under the restriction sampler -/

section

variable {n u d m t L : ℕ}
local notation "Fn" => Bits n → Bool
open BooleanRestriction (cascade spread spread_at run_free draw enough)
open Parity (combine)

theorem spread_agree (e : Fin u ↪ Fin n) (j : Fin n) {x y : Bits u}
    (h : ∀ i, e i = j → x i = y i) : spread e x j = spread e y j := by
  unfold BooleanRestriction.spread
  split
  next he => exact h _ he.choose_spec
  · rfl

theorem cascade_agree (ρ : Tape n L d) (j : Fin n) {x y : Bits n} (h : x j = y j) :
    cascade ρ x j = cascade ρ y j := by
  induction d generalizing x y with
  | zero => exact h
  | succ d ih =>
    simp only [cascade,Function.comp_apply]
    apply ih
    simp [BooleanRestriction.run,h]

theorem draw_toggle (hn : u ≤ n) (ρ : Tape n L d) (i : Fin u) :
    ∃ j, ∀ x, draw hn ρ (toggle i x) = toggle j (draw hn ρ x) := by
  have he (e : Fin u ↪ Fin n) (x : Bits u) (j : Fin n) (hj : j ≠ e i) :
      spread e (toggle i x) j = spread e x j := by
    apply spread_agree
    intro a ha
    exact toggle_ne (fun h ↦ hj (ha.symm.trans (congrArg e h))) x
  unfold draw
  split
  next h =>
    refine ⟨h.choose i,fun x ↦ ?_⟩
    funext j
    by_cases hj : j = h.choose i
    · subst j
      simp only [toggle_at,Function.comp_apply,run_free ρ _ (h.choose_spec i),spread_at]
    · rw [toggle_ne hj]
      exact cascade_agree ρ j (he _ _ j hj)
  · refine ⟨Fin.castLEEmb hn i,fun x ↦ ?_⟩
    funext j
    by_cases hj : j = Fin.castLEEmb hn i
    · subst j
      simp only [toggle_at,spread_at]
    · rw [toggle_ne hj]
      exact he _ _ j hj

theorem combine_toggle (s x : Bits n) (i : Fin n) :
    combine s (toggle i x) = toggle i (combine s x) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [toggle_at]
    simp only [Parity.combine,toggle_at]
    cases s i <;> cases x i <;> rfl
  · rw [toggle_ne hj]
    simp only [Parity.combine,toggle_ne hj]

theorem Sign.sample {σ : Bits n → ℝ} (h : Sign σ) (hn : u ≤ n) (p : Bits n × Tape n L d) :
    Sign (σ ∘ BooleanRestriction.sample hn p) := by
  refine ⟨fun x ↦ h.1 _,?_⟩
  intro i _ x
  obtain ⟨j,hj⟩ := draw_toggle hn p.2 i
  simp only [Function.comp_apply,BooleanRestriction.sample,hj,combine_toggle]
  exact h.2 j (by simp) _

noncomputable def cost (m d t : ℕ) := ((m:ℝ)+1)^d * (1/2:ℝ)^t + t * (1/2:ℝ)^t

theorem formula_corr {f : Fn} (hf : Formula m d f) (ht : 2 ≤ t)
    (hr : t * ((2*(8*t)+1)^d * t) ≤ n) : Corr (cost m d t) (bitValue ∘ f) := by
  have hn : t ≤ n := by
    refine le_trans (Nat.le_mul_of_pos_right _ ?_) hr
    have : 0 < t := by omega
    positivity
  intro σ hs
  rw [BooleanRestriction.sample_uniform (d := d) (L := 8*t) hn]
  exact (Finset.abs_expect_le _ _).trans
    ((Finset.expect_le_expect (fun p _ ↦ miss_bound (hs.sample hn p) (f ∘ sample hn p))).trans
      (BooleanRestriction.sample_short hn hr (by omega) le_rfl ht hf))

theorem average_corr {f : Bits n → ℝ} (hf : Average m d f) (ht : 2 ≤ t)
    (hr : t * ((2*(8*t)+1)^d * t) ≤ n) : Corr (cost m d t) f := by
  obtain ⟨I,hI,p,g,hp,hh,hg,he⟩ := hf
  rw [funext he]
  exact Corr.mix p (fun i ↦ bitValue ∘ g i) hp hh (fun i ↦ formula_corr (hg i) ht hr)

open BooleanRestriction (depthBound depth_space depth_lower depth_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

noncomputable def rate (d m k : ℕ) := cost m d (depthBound (d+1) k)

theorem rate_nonneg (d m k : ℕ) : 0 ≤ rate d m k := by unfold rate cost; positivity

theorem rate_negligible (d : ℕ) (P : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (rate d (P.eval k) k)) := by
  apply negligible_ofReal_add
  · simpa using scaled ((P+1)^d) (depth_negligible (d+1))
  · refine negligible_of_eventuallyLE ?_ (scaled (Polynomial.X + 1) (depth_negligible (d+1)))
    filter_upwards [depth_space (d+1) 1] with k hk
    rw [one_mul] at hk
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    simpa using ((Nat.le_self_pow (by omega : d+1+1 ≠ 0) _).trans hk)

theorem eventual_corr (d : ℕ) :
    ∀ᶠ k in atTop, ∀ (m : ℕ) (f : Bits (k+1) → ℝ), Average m d f → Corr (rate d m k) f := by
  filter_upwards [depth_space (d+1) (17^d)] with k hk
  intro m f hf
  let t := depthBound (d+1) k
  have ht : 2 ≤ t := depth_lower _ _
  have h : 2*(8*t)+1 ≤ 17*t := by omega
  apply average_corr hf ht
  calc
    _ ≤ t * ((17*t)^d * t) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h d))
    _ = 17^d * t^(d+1+1) := by ring
    _ ≤ k+1 := hk

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeParity
