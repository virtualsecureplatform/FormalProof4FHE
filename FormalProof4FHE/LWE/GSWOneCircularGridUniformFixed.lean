import FormalProof4FHE.LWE.GSWOneCircularGridPrecisionCardinality

/-! # The uniform comparison for every fixed grid translation -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridUniform

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open AffineRelations (group proxy fee terms)
open FreshLabels (Kernel)
open FreshEntropy (reserve)
open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message penalty)
open UpperClass (phase fiber)
open ParityGrid (Layout encode)
open GridPrecision (Words)
open RelationNoise (rotate)

/-! ## Ordinary LWE on any fixed grid translation -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))

def Bound (r g : ℕ) (ε : ℝ) :=
  ∀ (t a : ℕ) (ι : Layout N t (a+2)) (l : Ks) (D : offer), r ≤ t → Mixture wire D g →
    ∀ z : obs, (𝔼 x, |score (translated k (encode ι l x) z) D - score fair D|) ≤ ε

theorem average (F : Ks → ℝ) :
    (∑ s, FreshLabels.weights (UpperClass.labels k ι) l s * F s) =
      𝔼 x, F (encode ι l x) := by
  rw [FreshLabels.average,UpperClass.labels,Finset.expect_image (GridRank.injective ι l).injOn]

theorem source : FreshEntropy.Source k
    (fun _ : Unit ↦ FreshLabels.weights (UpperClass.labels k ι) l) (fun _ ↦ (1/2:ℝ)^t) := by
  apply FreshEntropy.of_cap
  · intro _ s
    unfold FreshLabels.weights
    split <;> positivity
  · have he := average k ι l (fun _ ↦ 1)
    simpa only [mul_one,Fintype.expect_const,Finset.univ_unique,Finset.sum_singleton] using he
  intro _ s
  simp only [FreshLabels.weights,UpperClass.cardinal]
  split
  · simp
  positivity

end

theorem ordinary (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Bound i (reserve i (dims (atRoot i))) (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := FreshEntropy.advice dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro t a ι l D ht hD z
  have hh : (∑ _u : Unit, (1/2:ℝ)^t) ≤ (1/2:ℝ)^reserve i (dims (atRoot i)) := by
    rw [Finset.univ_unique,Finset.sum_singleton]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
  have hu := hi Unit _ _ (fun _ ↦ D) (fun _ ↦ z) (source i ι l) hh (fun _ ↦ hD)
  rw [FreshEntropy.error,Finset.univ_unique,Finset.sum_singleton,average] at hu
  exact hu

/-! ## Uniform changes even at a fixed grid translation -/

section

open NativeHints (body_formula lowerPart)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "hClass" => group k (fiber k ι l) (phase k)

local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "Dirs" => ClassRank.Directions k (phase k) (fiber k ι l)
local notation "Input" => Words k t (a+2)

theorem discard (D : offer) (s : Ks) (v : Y) :
    |adj D s (sig s + v) - adj D s (phase k s + v)| ≤ penalty k := by
  rw [NativeHints.decomposition k allBits s,add_right_comm,UpperClass.phase,body_formula,body_formula]
  apply PlantedMasks.uniform_bound
  intro A
  unfold NativeHints.trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (flood _ _ _ _ _ (NativeHints.lower_bound k allBits s) (fun b ↦ D (save (A,b))))

noncomputable def change (w : Input) : Y := (GridPrecision.draw k ι l w).val

noncomputable def distance (D : offer) (s : Ks) (z : Y) :=
  𝔼 w : Input, |adj D s (sig s + (change k ι l w + z)) - score fair D|

theorem comparison (D : offer) (z : Y) :
    ∃ (A : Mask) (b : Y), ∀ s ∈ fiber k ι l,
      distance k ι l D s z ≤ (penalty k + fee k) +
        𝔼 w : Dirs, |score (translated k s (-A,b+(w.val+z))) D - score fair D| := by
  obtain ⟨A,b,h⟩ := proxy k (fiber k ι l) (phase k)
  refine ⟨A,b,fun s hs ↦ ?_⟩
  obtain ⟨v,hv,h'⟩ := h s hs
  have he : distance k ι l D s z =
      𝔼 w : Dirs, |adj D s (sig s + (w.val+z)) - score fair D| :=
    Fintype.expect_equiv (GridPrecision.parameters k ι l).toEquiv _ _ (fun _ ↦ rfl)
  rw [he]
  refine rotate hClass (fun u ↦ adj D s (sig s + (u+z)))
    (fun w ↦ score (translated k s (-A,b+(w+z))) D) _ _ v hv ?_
  intro w
  refine (abs_sub_le _ (adj D s (phase k s + (v+w+z))) _).trans
    (add_le_add (discard k D s _) ?_)
  rw [add_assoc v,← add_assoc (phase k s)]
  exact h' D (w+z)

variable {r g : ℕ} {ε : ℝ}

theorem finite (h : Bound k r g ε) (ht : r ≤ t) (D : offer) (hD : Mixture wire D g) (z : Y) :
    (𝔼 x, distance k ι l D (encode ι l x) z) ≤ penalty k + fee k + ε := by
  obtain ⟨A,b,hb⟩ := comparison k ι l D z
  refine (Finset.expect_le_expect (fun x _ ↦ hb _ ⟨x,rfl⟩)).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_comm]
  exact add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h t a ι l D ht hD _)

theorem blank_bound (h : Bound k r g ε) (ht : r ≤ t) (D : offer) (hD : Mixture wire D g) :
    (𝔼 x, |fix D (encode ι l x) (blank k) - score fair D|) ≤ ε := by
  simp_rw [as_message]
  exact h t a ι l D ht hD _

end

end

end FormalProof4FHE.LWE.GSWOneCircular.GridUniform
