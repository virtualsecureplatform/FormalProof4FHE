import FormalProof4FHE.LWE.GSWOneCircularUpperClassReduction

/-! # Rank bounds on translated parity grids -/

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

/-! ## Random translations of a parity grid -/

section

open ParityGrid (Layout encode code belongs)
open RelativeMask (Approx localTest)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

variable {t a : ℕ}
variable (ι : Layout (dimension k) t (a+2))

def fiber (l : Ks) : Set Ks := {s | belongs ι l s}

noncomputable def labels (s : Ks) : Finset Ks := Finset.univ.image (encode ι s)

theorem cardinal (s : Ks) : (labels k ι s).card = 2^t := by
  rw [labels,Finset.card_image_of_injective _ (GridRank.injective ι s)]
  simp [Bits]

theorem membership (s l : Ks) (h : 0 < FreshLabels.weights (labels k ι) s l) :
    s ∈ fiber k ι l := by
  have hl : l ∈ labels k ι s := by
    by_contra hn
    simp [FreshLabels.weights,hn] at h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hl
  refine ⟨x,?_⟩
  funext i
  change (code ι x i ^^ (code ι x i ^^ s i)) = s i
  simp

theorem affordable (d : ℕ) (h : GridRank.overhead k d ≤ t) :
    Kernel k (reserve k d) (FreshLabels.weights (labels k ι))
      (fun _ ↦ ((2^t:ℕ):ℝ)⁻¹) := by
  apply FreshLabels.allowed k (reserve k d) _ _ (by positivity) (fun s ↦ (cardinal k ι s).ge)
  change reserve k d + 3 ≤ t at h
  have hcard : Fintype.card Ks = 2^N := by simp [Bits]
  rw [hcard]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem total (d L : ℕ) (h : 4*(L+1)*2^reserve k d ≤ 2^t) :
    (∑ _l : Ks, ((2^t:ℕ):ℝ)⁻¹ * (4 * ((L+1:ℕ):ℝ))) * (2:ℝ)^reserve k d ≤ 2^N := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,FreshLabels.card_keys,mul_assoc,
    mul_assoc,← div_eq_inv_mul]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem supported {L d : ℕ} (h : GridRank.overhead k d ≤ t) (hL : L ≤ 2^(t-GridRank.overhead k d))
    {η : ℝ} {D : offer}
    (he : ∀ l, Approx k (includeShift k (phase k) (fiber k ι l)) D L η) :
    Supported k d D (η+η) := by
  refine of_kernel k (affordable k ι d h) _ (membership k ι)
    (fun _ ↦ 4 * ((L+1:ℕ):ℝ)) ?_ (total k d L ?_) (fun l ↦ ClassRank.of_approx k (he l))
  · intro j
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hb : L+1 ≤ 2 * 2^(t-GridRank.overhead k d) := by
    have hp : 0 < 2^(t-GridRank.overhead k d) := by positivity
    omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hb)).trans ?_
  rw [← mul_assoc,show 4*2 = 2^3 by decide,← pow_add,← pow_add]
  change reserve k d + 3 ≤ t at h
  change 2^(3+(t-(reserve k d+3))+reserve k d) ≤ 2^t
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rank {d : ℕ} (h : GridRank.overhead k d ≤ t) {D : offer}
    (he : ∀ l X, (Matrix.of (localTest k (includeShift k (phase k) (fiber k ι l)) D X)).rank
      ≤ 2^(t-GridRank.overhead k d)) : Supported k d D 0 := by
  simpa only [zero_add] using supported k ι h le_rfl
    (fun l ↦ RelativeMask.exact_rank k _ _ (he l))

end

end

/-! ## Translated grids with variable size and local rank -/

section

open ParityGrid (Layout)
open RelativeMask (Approx localTest)

def Admissible (k d : ℕ) (D : ViewObserver k) (η : ℝ) :=
  ∃ (a t : ℕ) (ι : Layout (dimension k) t (a+2)), GridRank.overhead k d ≤ t ∧
    ∀ l, Approx k (includeShift k (phase k) (fiber k ι l)) D (2^(t-GridRank.overhead k d)) η

/-- A different grid and a different real approximation can be used
at each parameter. The grid translation is internal to the proof. -/
theorem family (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Admissible i (dims (atRoot i)) (D i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  refine original dims hd hl P D hD _ (negligible_ofReal_add hη hη) ?_
  filter_upwards [h] with i hi
  obtain ⟨a,t,ι,ho,he⟩ := hi
  exact supported i ι ho le_rfl he

theorem exact_family (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P)
    (h : ∀ᶠ i in atTop, Supported i (dims (atRoot i)) (D i) 0) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  apply original dims hd hl P D hD (fun _ ↦ 0) _ h
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

end

end FormalProof4FHE.LWE.GSWOneCircular.UpperClass
