import FormalProof4FHE.LWE.GSWOneCircularInternalCountsComparison

/-! # Original fresh advantage from one internal comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.InternalCounts

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

/-! ## Comparison on the internal columns with one count per projected row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

def Ordinary (r g : ℕ) (ε : ℝ) :=
  ∀ (J : Type) [Fintype J], Fintype.card J * 2^r ≤ 2^N →
    ∀ (a : Ks → J) (z : J → obs) (D : J → offer),
    (∀ j, Mixture wire (D j) g) →
    (𝔼 s, FreshLabels.deviation k (D (a s)) (z (a s)) s) ≤ ε

theorem labeled {r g : ℕ} {D : offer} {ε : ℝ}
    (h : Ordinary k r g ε) (hD : Mixture wire D g)
    (T : set) (ht : r ≤ T.card) :
    NativeHints.comparison k T D ≤ ε + ε := by
  have hn := Finset.card_le_univ T
  rw [Fintype.card_fin] at hn
  have hh : Fintype.card (Label k T) * 2^r ≤ 2^N := by
    simp only [Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,
      Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := h _ hh (record k T) (adjust k T) (fun _ ↦ D) (fun _ ↦ hD)
  have hv := h _ hh (record k T) (fun _ ↦ stamp (native k) Pub (blank k))
    (fun _ ↦ D) (fun _ ↦ hD)
  refine le_trans ?_ (add_le_add hu hv)
  rw [NativeHints.comparison,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [NativeHints.proxy_body,as_message]
  exact (abs_sub_le _ (score fair D) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem finite {d g : ℕ} {D : offer} {ε ρ δ : ℝ}
    (h : Close k d g ε) (ho : Ordinary k (reserve k d) g ρ)
    (hD : Mixture wire D g) (T : set) (ht : reserve k d ≤ T.card)
    (hc : closeAt k T d D δ) :
    adv D ≤ ((NativeHints.penalty k + (ρ+ρ)) + (ε+ε)) + δ := by
  have hx := (NativeHints.residual_bound k T D).trans
    (add_le_add le_rfl (labeled k ho hD T ht))
  have hh : NativeHints.internalGap k T D ≤ (ε+ε)+δ :=
    (Finset.abs_expect_le _ _).trans (compress k h hD T hc)
  linarith only [(abs_le.mp hx).2,hh]

end

theorem bounds (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε ρ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      negligible (fun i ↦ ENNReal.ofReal (ρ i)) ∧
      ∀ᶠ i in atTop, Close i (dims (atRoot i)) (P.eval i) (ε i) ∧
        Ordinary i (reserve i (dims (atRoot i))) (P.eval i) (ρ i) := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer dims hd hl P
  obtain ⟨ρ,hr,hh⟩ := FreshLabels.deterministic dims hd hl P
  exact ⟨ε,ρ,he,hr,h.and hh⟩

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (δ : ℕ → ℝ) (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ht : ∀ᶠ i in atTop, ∃ T, reserve i (dims (atRoot i)) ≤ Finset.card T ∧
      closeAt i T (dims (atRoot i)) (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,ρ,he,hr,h⟩ := bounds dims hd hl P
  have hv := negligible_ofReal_add NativeHints.penalty_small (negligible_ofReal_add hr hr)
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hv (negligible_ofReal_add he he)) hδ)
  filter_upwards [h,ht] with i hi hh
  obtain ⟨T,ht,hc⟩ := hh
  exact ENNReal.ofReal_le_ofReal (finite i hi.1 hi.2 (hD i) T ht hc)

/-! ## An explicit prefix under the two-width assumption -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable Through)

def activeCount (k : ℕ) := reserve k (twoWidths (atRoot k))

def firstSet (k : ℕ) : Finset (Fin (dimension k)) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (activeCount k) (dimension k)))

theorem first_size : ∀ᶠ i in atTop, (firstSet i).card = activeCount i := by
  filter_upwards [GridExposure.price] with i hi
  have hn : GridExposure.seeds i ≤ dimension i := by
    refine (GridExposure.size_limit i).trans ?_
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  change activeCount i + 3 ≤ GridExposure.seeds i at hi
  rw [firstSet,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left (by omega)]

theorem combined_bound (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      ∀ (δ : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (δ i)) →
      (∀ᶠ i in atTop, closeAt i (firstSet i) (twoWidths (atRoot i)) (D i) (δ i)) →
        negligible (fun i ↦ ENNReal.ofReal
          (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P D hD δ hδ hc ↦ security twoWidths twoWidths_fits hl P D hD δ hδ ?_⟩
  filter_upwards [first_size,hc] with i hi hu
  exact ⟨firstSet i,hi.ge,hu⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.InternalCounts
