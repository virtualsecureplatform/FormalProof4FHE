import FormalProof4FHE.LWE.GSWOneCircularIntervalOrderSecurity

/-! # Covering a typical secret with an independent uniform set -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PositiveSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

open IntervalDepth (law)

open OuterLWE (value)

open ActiveSet (picks)
open NativeWord (ones penalty penalty_large penalty_le)
open IntervalOrder (Large atSet)

/-! ## A polynomial fraction of sets with all selected bits equal to one -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "m" => FreeSet.amount k
local notation "K" => (k+1)
local notation "few" => dimension k / 4 + FreeSet.amount k
local notation "p" => (k+1)^2

def sets : Finset Rows := Finset.univ.powersetCard m

theorem fraction {n r a : ℕ} (hn : n ≤ 4 * (r+1-a)) :
    n.choose a ≤ 4^a * r.choose a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos a)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.descFactorial_le_pow n a).trans ((Nat.pow_le_pow_left hn a).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial r a)

theorem threshold (hk : FreeSet.Ready k) : 3*(few+k) ≤ N := by
  have hm : m ≤ k := hk.2.2.trans (Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero k)))
  have hn : 24*k ≤ N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hh : 12 ≤ K^4 := le_trans (by decide : 12 ≤ 4^4)
      (Nat.pow_le_pow_left (by have := hk.1; omega) _)
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_right K hh]
  omega

theorem plenty (hk : FreeSet.Ready k) : Large k (sets k) := by
  refine IntervalOrder.large k ?_ (fun A h ↦ (Finset.mem_powersetCard.mp h).2) hk
  rw [sets,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  have he := FreeSet.enough k hk.2.2
  rw [mul_comm] at he
  apply FreshSphere.choose_lower
  have := Nat.mul_le_mul_left m (Nat.succ_pos k)
  apply Nat.le_sub_of_add_le
  nlinarith

theorem sparse (hk : FreeSet.Ready k) (s : Ks) (hs : few ≤ (ones s).card) :
    (sets k).card ≤ p * (picks m s).card := by
  have hh : 4^m ≤ p := by
    have h : 2^m ≤ K := (Nat.pow_le_pow_right (by decide) hk.2.2).trans
      (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
    rw [show 4 = 2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left h _
  rw [sets,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
    picks,Finset.card_powersetCard]
  exact (fraction (by omega)).trans (Nat.mul_le_mul_right _ hh)

theorem member (s : Ks) {A : Rows} (ha : A ∈ picks m s) :
    A ∈ sets k ∧ A.card = m := by
  have h := (Finset.mem_powersetCard.mp ha).2
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A,h⟩,h⟩

end

/-! ## Averaging the quantities tested under a fixed addition -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "m" => FreeSet.amount k
local notation "δ₀" => IntervalBits.loss k (width (FreeSet.index k))
local notation "µ" => noise k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "few" => dimension k / 4 + FreeSet.amount k
local notation "rare" => (1/2:ℝ)^k
local notation "p" => (k+1)^2

theorem point (hk : FreeSet.Ready k) (s : Ks) (f : ℝ)
    (hf : 0 ≤ f) (hu : f ≤ 1) (g₀ : Rows → ℝ) (hg : ∀ A ∈ sets k, 0 ≤ g₀ A)
    (h : ∀ A ∈ picks m s, f ≤ g₀ A) :
    f ≤ (↑(p : ℕ):ℝ) * (𝔼 A ∈ sets k, g₀ A) + penalty (few) s := by
  have hp : 0 ≤ penalty (few) s := by unfold penalty; positivity
  by_cases hs : few ≤ (ones s).card
  · refine le_add_of_le_of_nonneg ?_ hp
    have hh := sparse k hk s hs
    have hm : 0 < ((sets k).card:ℝ) := by
      obtain ⟨a,_,ha⟩ := plenty k hk
      exact_mod_cast (lt_of_lt_of_le (by positivity) ha)
    rw [Finset.expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ hm,mul_comm f]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hf) ?_
    rw [Nat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum h).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ ha ↦ (member k s ha).1)
      (fun A ha _ ↦ hg A ha)
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (Finset.expect_nonneg hg))
    (hu.trans (penalty_large s (le_of_not_ge hs)))

theorem average (hk : FreeSet.Ready k) (f : Ks → ℝ) (g₀ : Ks → Rows → ℝ)
    (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) (hg : ∀ s, ∀ A ∈ sets k, 0 ≤ g₀ s A)
    (h : ∀ s, ∀ A ∈ picks m s, f s ≤ g₀ s A) :
    (𝔼 s, f s) ≤ (↑(p : ℕ):ℝ) * (𝔼 A ∈ sets k, 𝔼 s, g₀ s A) + rare := by
  refine (Finset.expect_le_expect fun s _ ↦ point k hk s _ (hf s).1 (hf s).2 _
    (hg s) (h s)).trans ?_
  rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_comm]
  exact add_le_add le_rfl (penalty_le (threshold k hk))

noncomputable def moved (D : offer) (s : Ks) (A : Rows) :=
  value k µ D s (0,signal s - ActiveProducts.correction k A)

noncomputable def residual (D : offer) (s : Ks) (A : Rows) :=
  |law k µ mark s D - moved k D s A|

noncomputable def mean (D : offer) := 𝔼 A ∈ sets k, 𝔼 s, residual k D s A

theorem selected (D : offer) (s : Ks) {A : Rows} (ha : A ∈ picks m s) :
    |moved k D s A - atSet k D A s| ≤ δ₀ := by
  rw [IntervalOrder.atSet,← ActiveSet.identity k D s A ha]
  exact ActiveProducts.erase k D s A

theorem cell (D : offer) (s : Ks) {A : Rows} (ha : A ∈ picks m s) :
    |law k µ mark s D - score idealView D| ≤
      residual k D s A + δ₀ + |atSet k D A s - score idealView D| :=
  (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
    (add_le_add (le_refl (residual k D s A)) (selected k D s ha))) le_rfl)

theorem unit (D : offer) (s : Ks) :
    |law k µ mark s D - score idealView D| ∈ Set.Icc (0:ℝ) 1 := by
  have hu : law k µ mark s D ∈ Set.Icc (0:ℝ) 1 := NativeParity.run_range _ _ _ _
  have hv : score idealView D ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
      probOutput_le_one).trans_eq ENNReal.toReal_one⟩
  exact ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨(sub_le_self _ hv.1).trans hu.2,
    (sub_le_self _ hu.1).trans hv.2⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PositiveSet
