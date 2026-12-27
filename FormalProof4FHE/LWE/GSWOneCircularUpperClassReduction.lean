import FormalProof4FHE.LWE.GSWOneCircularUpperClassStructure

/-! # Security with class shifts confined to upper levels -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.UpperClass

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Mass" => Bits (dimension k) → ℝ
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)

def Supported (d : ℕ) (D : offer) (η : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (μ : J → Mass) (b r : J → ℝ) (C : J → Set Ks),
    Fits k d μ b r ∧ (∀ s, (∑ a, μ a s) = 1/Keys) ∧
    (∀ a s, 0 < μ a s → s ∈ C a) ∧
    (∀ a, Energy k (includeShift k (phase k) (C a)) D (r a) η)

theorem reduce {J : Type} [Fintype J] {μ : J → Mass} {b : J → ℝ} (D : offer)
    (hs : Source k μ b) (h : ∀ s, (∑ a, μ a s) = 1/Keys) :
    adv D ≤ penalty k + ((∑ a, gap k D (phase k) (μ a)) + FreshEntropy.error k μ (fun _ ↦ D)
      (fun _ ↦ stamp (native k) Pub (blank k))) := by
  rw [NativeHints.advantage_eq,Finset.expect_sub_distrib]
  refine (abs_sub_le _ (𝔼 s, adj D s (phase k s)) _).trans (add_le_add ?_ ?_)
  · exact PlantedMasks.uniform_bound fun s ↦ erase_lower k D allBits s
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [ClassRank.marginal k μ h]
  unfold FreshEntropy.error gap
  simp_rw [← NativeHints.as_message]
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
    (h : ∀ᶠ i in atTop, Supported i (dims (atRoot i)) (D i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,ht⟩ := ClassRank.security dims hd hl P
  obtain ⟨δ,hδ,hb⟩ := FreshEntropy.advice dims hd hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeHints.penalty_small
    (negligible_ofReal_add (negligible_ofReal_add he hη) hδ))
  filter_upwards [h,ht,hb] with i hi hs hc
  obtain ⟨J,hJ,μ,b,r,C,hf,hm,hu,ha⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  refine (reduce i (D i) hf.1 hm).trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · exact hs J μ b r (η i) C (fun _ ↦ phase i)
      (fun _ ↦ D i) hf hu (fun _ ↦ hD i) ha
  exact hc J μ b _ _ hf.1 hf.2.2.1 (fun _ ↦ hD i)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)

variable {J : Type} [Fintype J] {p : Bits (dimension k) → J → ℝ}
    {b : J → ℝ} {d : ℕ} {D : ViewObserver k}

theorem of_kernel (hp : Kernel k (reserve k d) p b)
    (C : J → Set Ks) (hc : ∀ s a, 0 < p s a → s ∈ C a)
    (r : J → ℝ) (hr : ∀ a, 1 ≤ r a)
    (hb : (∑ a, b a * r a) * (2:ℝ)^reserve k d ≤ 2^N)
    {η : ℝ} (he : ∀ a, Energy k (includeShift k (phase k) (C a)) D (r a) η) :
    Supported k d D η := by
  refine ⟨J,inferInstance,FreshLabels.joint k p,fun a ↦ b a / Keys,r,C,
    ClassRank.batch k (FreshLabels.source k hp) hr ?_,?_,?_,he⟩
  · simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,FreshLabels.card_keys]
    exact hb
  · intro s
    simp only [FreshLabels.joint,← Finset.sum_div,hp.normalized]
  intro a s ha
  exact hc s a ((div_pos_iff_of_pos_right (by positivity : 0 < Keys)).mp ha)

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperClass
