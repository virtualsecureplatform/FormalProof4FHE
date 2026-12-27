import FormalProof4FHE.LWE.GSWOneCircularSplitMeanProtocol

/-! # Fresh security from a tail bound for disjoint input blocks -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitMean
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)
open RowColumn (rate change Flat)
open NativeHints (Label restore)

open DigitSlice (maskAt draw)
open RowColumn (branch compressed)
open BitPlane (table)

open DigitPanel (entry board)
open PanelBlock (prior outside mix cut allowance marked)
open RowChoices (charge charge_nn)

open PairRows (order)
open LocalPanels (reserve free matrix)
open NativeHints (expose)
open PanelBlock (internal)

open DigitPanel (randomize)
open LocalPanels (displaced)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (abs_mean)

open LocalAverage (localMean mean)
open DigitPanel (probe_mean)

open SplitKey (Same vary cell)
open OrientationResidual (Dialogue stop stop_random stop_le stop_sub excess)

section

variable (k : ℕ)
local notation "Rows" => Finset (Fin (dimension k))

local notation "offer" => ViewObserver k

def Check (d : ℕ) (D : offer) (T : Rows) (δ : ℝ) :=
  SplitKey.Check k d T (fun U c l a ↦ ∃ e, Approximates k U D c l a e ∧
    Rare k U (order k T) c l d e δ)

def Short (d : ℕ) (D : offer) (T : Rows) (δ : ℝ) :=
  SplitKey.Check k d T (fun U c l a ↦ ∃ e, Tail k U D c l a e ∧
    Rare k U (order k T) c l d e δ)

theorem short {d : ℕ} {D : offer} {T : Rows} {δ : ℝ} (h : Short k d D T δ) :
    Check k d D T δ := by
  refine ⟨h.1,fun c i j b ha hi hj l hl hw ↦ ?_⟩
  obtain ⟨U,hu,hc,e,he,hr⟩ := h.2 c i j b ha hi hj l hl hw
  exact ⟨U,hu,hc,e,tail k U D c l _ he,hr⟩

theorem allowed {d : ℕ} {D : offer} {T : Rows} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Check k d D T δ) : MeanDigit.Allows k d D (order k T) δ := by
  intro c i j b ha l hl hw
  by_cases hi : i ∈ T ∧ j ∈ T
  · obtain ⟨U,hu,hc,e,he,hr⟩ := h.2 c i j b ha hi.1 hi.2 l hl hw
    exact ⟨U,hc,test k U D (order k T) c l hw he hr (SplitKey.collapse k D T U hu ha hi l)⟩
  refine ⟨T,h.1,MeanDigit.exact_test k T D (order k T) c l hδ fun X u w ↦ ?_⟩
  exact (SplitKey.empty k D T ha hi l X u w).trans (one_le_pow₀ (by norm_num))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

open PrecisionGates (twoWidths twoWidths_fits)

def Eligible (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∃ T, Check i (d (atRoot i)) (D i) T (δ i)

def Brief (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∃ T, Short i (d (atRoot i)) (D i) T (δ i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (h : Eligible d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,h⟩ := h
  refine MeanDigit.security d hd hl P D hD ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp,T,ht⟩ := hi
  exact ⟨hp,order i T,allowed i hp ht⟩

theorem overflows (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (h : Brief d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,h⟩ := h
  refine security d hd hl P D hD ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp,T,ht⟩ := hi
  exact ⟨hp,T,short i ht⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Brief twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,overflows twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitMean
