import FormalProof4FHE.LWE.GSWOneCircularSummaryPairsViews

/-! # Security from a short response label and selected pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SummaryPairs
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Prog" k:arg => Correction.Affine.Body k → ViewObserver k
local notation "Build" i:arg F:arg p:arg => Mixture (StoredParity.Circuit.wires i) F p

def Extension (i d p m : ℕ) (D : ViewObserver i) (F : Prog i) :=
  F 0 = D ∧ (∀ v, Build i (F v) p) ∧ LabelledBlock.Family i d m F

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    {b : ℕ → ℝ} (hb : negligible (fun i ↦ ENNReal.ofReal (b i)))
    (hf : ∀ᶠ i in atTop, ∃ F : Prog i, Extension i (d (atRoot i)) (P.eval i) (J.eval i) (D i) F ∧
      ∃ T, d (atRoot i) ≤ T.card ∧ Controlled i F T (b i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,he,ht⟩ := LabelledBlock.uniform_bound d hd hl P J
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (PairMass.penalty he) (negligible_ofReal_add hb hb))
  filter_upwards [ht,hf] with i hi ho
  obtain ⟨F,⟨h0,hg,hs⟩,T,hm,h⟩ := ho
  rw [← h0]
  exact ENNReal.ofReal_le_ofReal (estimate i F T h (hi F hg hs) hm)

def Uses (d r : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ P J : Polynomial ℕ, ∀ᶠ i in atTop, ∃ F : Prog i,
    Extension i (d (atRoot i)) (P.eval i) (J.eval i) (D i) F ∧ MixtureOf i F (r i)

theorem coins (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (D : ∀ i, ViewObserver i) (hf : Uses d r D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨P,J,h⟩ := hf
  refine security d hd hl P J D PairCertificates.tail_small ?_
  filter_upwards [h,hr,BlockChance.fits hd] with i hi hg hm
  obtain ⟨F,hF,hu⟩ := hi
  obtain ⟨T,ht⟩ := StoredDifferences.block_of_size i hm
  rw [← ht] at hg
  exact ⟨F,hF,T,ht.ge,of_mixture i F T hg hu⟩

theorem read (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, ∃ F : Prog i, F 0 = D i ∧ (∀ v, Build i (F v) (P.eval i)) ∧
      LabelledBlock.Summary i F (J.eval i) ∧ Determines i F (r i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine coins d hd hl hr D ⟨P,J,?_⟩
  filter_upwards [hf] with i hi
  obtain ⟨F,h0,hg,hs,h⟩ := hi
  exact ⟨F,⟨h0,hg,LabelledBlock.summary i F hs⟩,of_certified i F (certified i F h)⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ D : ∀ i, ViewObserver i, Uses twoWidths BlockChance.limit D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,coins twoWidths twoWidths_fits hl BlockChance.limit_range⟩

theorem sums (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {r : ℕ → ℕ} (hr : BlockChance.Range d r) (P J B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hf : ∀ᶠ i in atTop, ∃ F : Prog i, Extension i (d (atRoot i)) (P.eval i) (J.eval i) (D i) F ∧
      Sums i F (r i) ↑(B.eval i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have hz : negligible (fun _ : ℕ ↦ ENNReal.ofReal 0) := by
    simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  refine security d hd hl P J D (FreshBlockMean.decay B hz hδ) ?_
  filter_upwards [hf,hr,BlockChance.fits hd] with i hi hg hm
  obtain ⟨F,hF,hu⟩ := hi
  obtain ⟨T,ht⟩ := StoredDifferences.block_of_size i hm
  rw [← ht] at hg
  refine ⟨F,hF,T,ht.ge,?_⟩
  rw [FreshBlockMean.loss,mul_zero,zero_add]
  exact of_sums i F T hg hu

end

end FormalProof4FHE.LWE.GSWOneCircular.SummaryPairs
