import FormalProof4FHE.LWE.GSWOneCircularClassRankSignal

/-! # A sum of ranks on the original fresh GSW key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ClassRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)

open BoundedMoment
open FreshEntropy (Source reserve)
open SourceRank (Close averaged replacement draw any_shift)
open RelativeMask (Approx localTest)
open RowResponse (difference)

/-! ## Original fresh GSW at a uniform marginal -/

section

open NativeHints (advantage_eq genuine_body as_message)
section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "Mass" => Bits (dimension k) → ℝ

local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)

def Supports (d : ℕ) (D : offer) (η : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (μ : J → Mass) (b r : J → ℝ) (C : J → Set Ks),
    Fits k d μ b r ∧ (∀ s, (∑ a, μ a s) = 1/Keys) ∧
    (∀ a s, 0 < μ a s → s ∈ C a) ∧
    (∀ a, Energy k (includeShift k sig (C a)) D (r a) η)

theorem marginal {J : Type} [Fintype J] (μ : J → Mass)
    (h : ∀ s, (∑ a, μ a s) = 1/Keys) (f : Ks → ℝ) :
    (𝔼 s, f s) = ∑ a, ∑ s, μ a s * f s := by
  rw [Finset.sum_comm,Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_mul,h,mul_one,← Finset.mul_sum,div_eq_inv_mul]

theorem reduce {J : Type} [Fintype J] {μ : J → Mass} {b : J → ℝ} (D : offer)
    (hs : Source k μ b) (h : ∀ s, (∑ a, μ a s) = 1/Keys) :
    adv D ≤ (∑ a, gap k D sig (μ a)) + FreshEntropy.error k μ (fun _ ↦ D)
      (fun _ ↦ stamp (native k) Pub (blank k)) := by
  rw [advantage_eq]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [marginal k μ h]
  unfold FreshEntropy.error gap
  simp_rw [← as_message,← genuine_body]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add le_rfl (abs_sub_comm _ _).le)) (hs.nonneg a s)

end

/-- Each label can use a different secret class, response group and
rank bound. Both branches are the original fresh GSW distributions. -/
theorem original (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Supports i (dims (atRoot i)) (D i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,ht⟩ := security dims hd hl P
  obtain ⟨δ,hδ,hb⟩ := FreshEntropy.advice dims hd hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he hη) hδ)
  filter_upwards [h,ht,hb] with i hi hs hc
  obtain ⟨J,hJ,μ,b,r,C,hf,hm,hu,ha⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  refine (reduce i (D i) hf.1 hm).trans (add_le_add ?_ ?_)
  · exact hs J μ b r (η i) C (fun _ ↦ StoredParity.signal (native i) (publicSamples i))
      (fun _ ↦ D i) hf hu (fun _ ↦ hD i) ha
  exact hc J μ b _ _ hf.1 hf.2.2.1 (fun _ ↦ hD i)

end

/-! ## A sum of local matrix ranks suffices -/

section

open FreshLabels (Kernel)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)

variable {J : Type} [Fintype J] {p : Bits (dimension k) → J → ℝ}
    {b : J → ℝ} {d : ℕ} {D : ViewObserver k}

theorem of_kernel (hp : Kernel k (reserve k d) p b)
    (C : J → Set Ks) (hc : ∀ s a, 0 < p s a → s ∈ C a)
    (r : J → ℝ) (hr : ∀ a, 1 ≤ r a)
    (hb : (∑ a, b a * r a) * (2:ℝ)^reserve k d ≤ 2^N)
    {η : ℝ} (he : ∀ a, Energy k (includeShift k sig (C a)) D (r a) η) :
    Supports k d D η := by
  refine ⟨J,inferInstance,FreshLabels.joint k p,fun a ↦ b a / Keys,r,C,
    batch k (FreshLabels.source k hp) hr ?_,?_,?_,he⟩
  · simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,FreshLabels.card_keys]
    exact hb
  · intro s
    simp only [FreshLabels.joint,← Finset.sum_div,hp.normalized]
  intro a s ha
  exact hc s a ((div_pos_iff_of_pos_right (by positivity : 0 < Keys)).mp ha)

theorem labeled (a : Ks → J) (r : J → ℕ)
    (hb : (∑ j, 4*(r j+1)) * 2^reserve k d ≤ 2^N)
    {η : ℝ} (he : ∀ j, Approx k (includeShift k sig {s | a s = j}) D (r j) η) :
    Supports k d D (η+η) := by
  let w (s : Ks) (j : J) : ℝ := if a s = j then 1 else 0
  have hr (j : J) : 1 ≤ (4:ℝ) * ((r j+1:ℕ):ℝ) := by
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (r j)]
  have hh : (∑ j, (1:ℝ) * (4 * ((r j+1:ℕ):ℝ))) * (2:ℝ)^reserve k d ≤ 2^N := by
    simp only [one_mul]
    exact_mod_cast hb
  have hp : Kernel k (reserve k d) w (fun _ ↦ 1) := by
    constructor
    · intro s j
      dsimp [w]
      split <;> norm_num
    · intro s
      simp [w]
    · intro s j
      dsimp [w]
      split <;> norm_num
    refine le_trans ?_ hh
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun j _ ↦ by rw [one_mul]; exact hr j) (by positivity)
  refine of_kernel k hp (fun j ↦ {s | a s = j}) ?_ _ hr hh (fun j ↦ of_approx k (he j))
  intro s j hs
  by_contra hn
  simp [w,show a s ≠ j from hn] at hs

theorem by_rank (a : Ks → J) (r : J → ℕ)
    (hb : (∑ j, 4*(r j+1)) * 2^reserve k d ≤ 2^N)
    (he : ∀ j X, (Matrix.of (localTest k (includeShift k sig {s | a s = j}) D X)).rank ≤ r j) :
    Supports k d D 0 := by
  simpa only [zero_add] using labeled k (D := D) a r hb
    (fun j ↦ RelativeMask.exact_rank k _ _ (he j))

end

end

end FormalProof4FHE.LWE.GSWOneCircular.ClassRank
