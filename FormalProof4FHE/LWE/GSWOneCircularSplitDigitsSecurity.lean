import FormalProof4FHE.LWE.GSWOneCircularSplitDigitsMasks

/-! # Fresh GSW with rare exceptions on private bit patterns -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitDigits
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

open IntervalBits (bitAt)
open SplitMean (point)

section

variable (k : ℕ)
local notation "Rows" => Finset (Fin (dimension k))

local notation "offer" => ViewObserver k

def AverageCost (d : ℕ) (D : offer) (T : Rows) (δ : ℝ) :=
  SplitKey.Check k d T (fun U c l a ↦ ∃ e, SplitMean.Tail k U D c l a e ∧
    Average k U c l e δ)

def Exceptions (d : ℕ) (D : offer) (T : Rows) (h : ℕ) :=
  SplitKey.Check k d T (fun U c l a ↦ ∃ e, SplitMean.Tail k U D c l a e ∧
    Few k U c l e h)

theorem average {d : ℕ} {D : offer} {T : Rows} {δ : ℝ} (h : AverageCost k d D T δ) :
    SplitMean.Short k d D T δ := by
  refine ⟨h.1,fun c i j b ha hi hj l hl hw ↦ ?_⟩
  obtain ⟨U,hu,hc,e,he,hr⟩ := h.2 c i j b ha hi hj l hl hw
  exact ⟨U,hu,hc,e,he,rare k U c l hw hr _ d⟩

theorem few {d : ℕ} {D : offer} {T : Rows} {b : ℕ} (h : Exceptions k d D T b) :
    AverageCost k d D T ((1/2:ℝ)^b) := by
  refine ⟨h.1,fun c i j g ha hi hj l hl hw ↦ ?_⟩
  obtain ⟨U,hu,hc,e,he,hr⟩ := h.2 c i j g ha hi hj l hl hw
  exact ⟨U,hu,hc,e,he,typical k U c l hw hr⟩

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

open PrecisionGates (twoWidths twoWidths_fits)

def Eligible (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∃ T, AverageCost i (d (atRoot i)) (D i) T (δ i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (h : Eligible d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,h⟩ := h
  refine SplitMean.overflows d hd hl P D hD ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp,T,ht⟩ := hi
  exact ⟨hp,T,average i ht⟩

theorem count_security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ T, Exceptions i (d (atRoot i)) (D i) T i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine security d hd hl P D hD ⟨_,DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨T,ht⟩ := hi
  exact ⟨by positivity,T,few i ht⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
        (∀ᶠ i in atTop, ∃ T, Exceptions i (twoWidths (atRoot i)) (D i) T i) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,count_security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitDigits
