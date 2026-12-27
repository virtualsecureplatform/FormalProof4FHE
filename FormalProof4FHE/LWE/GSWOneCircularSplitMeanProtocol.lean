import FormalProof4FHE.LWE.GSWOneCircularMeanDigitSecurity
import FormalProof4FHE.LWE.GSWOneCircularOrientationResidualTail

/-! # Two-way communication with long paths on exceptional inputs -/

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

/-! ## Approximation from the chance of a long conversation -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ

variable (U : Finset (Fin (dimension k)))

variable (D : ViewObserver k) (c : Fin (count k)) (l a : ℕ)

def Approximates (e : Obs → ℝ) :=
  ∀ (A : Mask) (b : Y), ∃ G : Y → Mask → ℝ, Random 1 a G ∧
    ∀ B y, Same k U c l A B → expose k U y = expose k U b →
      |test k D (B,y) - G y B| ≤ e (B,y)

/-- Only the shared data may be used to select a protocol.
The two parties may alternate, with any distribution of public coins. -/
def Tail (e : Obs → ℝ) :=
  ∀ (A : Mask) (b : Y), ∃ (J : Type) (_ : Fintype J) (p : J → ℝ)
      (F : J → Y → Mask → ℝ) (C : J → Y → Mask → ℕ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Dialogue 1 (F i) (C i)) ∧
    ∀ B y, Same k U c l A B → expose k U y = expose k U b →
      (∀ i, F i y B ∈ Set.Icc (0:ℝ) 1) ∧
      test k D (B,y) = ∑ i, p i * F i y B ∧ excess a p C y B ≤ e (B,y)

theorem tail {e : Obs → ℝ} (h : Tail k U D c l a e) : Approximates k U D c l a e := by
  intro A b
  obtain ⟨J,hJ,p,F,C,hp,hs,hc,hf⟩ := h A b
  refine ⟨_,stop_random a p F C hp hs hc 0 (by simp),?_⟩
  intro B y hb hy
  obtain ⟨hi,he,hr⟩ := hf B y hb hy
  obtain ⟨hl,hu⟩ := stop_le a p F C hp y B hi
  rw [he,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (sub_le_sub hu le_rfl).trans ((stop_sub a p F C y B).trans_le hr)

def point (c : Col) (l : ℕ) (X : Obs) (u : V) (w t x : Ks) : Obs :=
  (vary k U c l X.1 u w x,X.2 + upperPart k U t)

theorem panel {e : Obs → ℝ} (hl : l < W)
    (h : Approximates k U D c l a e) (X : Obs) (u : V) (w : Ks) :
    ∃ G : Sq, Random 1 a G ∧ ∀ t x,
      |cell k D U c l X u w t x - G t x| ≤ e (point k U c l X u w t x) := by
  obtain ⟨G,hg,he⟩ := h (vary k U c l X.1 u w w) X.2
  refine ⟨_,hg.pull (fun t ↦ X.2 + upperPart k U t) (vary k U c l X.1 u w),?_⟩
  intro t x
  exact he _ _ (SplitKey.fixed k U c hl X.1 u w w x) (SplitKey.exposed k U X.2 t)

end

/-! ## Sampling the cost at the comparison input -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "W" => width k

variable (U : Finset (Fin (dimension k)))
local notation "Tables" => HelperEntropy.Observation k → NativeHints.Label k U →
  (Fin (dimension k) → ZMod (modulus k)) → Bits (dimension k) →
  Bits (dimension k) → Bits (dimension k) → ℝ

variable (D : ViewObserver k) (σ : Equiv.Perm (Fin (count k))) (c : Fin (count k)) (l : ℕ)

noncomputable def fault (d : ℕ) (e : Obs → ℝ) (y : RingK) :=
  localMean k U d (fun X a u w t ↦ 𝔼 x,
    e (point k U c l (MeanDigit.base k U σ c y X a) u w t x))

def Rare (d : ℕ) (e : Obs → ℝ) (δ : ℝ) :=
  ∀ y, fault k U σ c l d e y ≤ δ

theorem uniform (d : ℕ) {e : Obs → ℝ} {δ : ℝ}
    (h : ∀ X u w t, (𝔼 x, e (point k U c l X u w t x)) ≤ δ) : Rare k U σ c l d e δ :=
  fun _ ↦ LocalAverage.local_uniform k U d fun _ _ _ _ _ ↦ h _ _ _ _

theorem test {d : ℕ} {e : Obs → ℝ} {δ : ℝ}
    (hl : l < W) (h : Approximates k U D c l (free k d U) e)
    (hr : Rare k U σ c l d e δ)
    (ht : ∀ X u w, matrix k D σ c U l X u w = cell k D U c l X u w) :
    MeanDigit.Test k U D σ c l d δ := by
  choose G hg he using panel k U D c l (free k d U) hl h
  intro y
  let B := MeanDigit.base k U σ c y
  let R : Tables := fun X a u w ↦ G (B X a) u w
  refine LocalAverage.interactive k U d (G := R) (fun X a u w ↦ hg _ _ _) ?_
  refine le_trans (LocalAverage.local_le k U d ?_) (hr y)
  intro X a u w t
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [MeanDigit.data,ht]
  exact he (B X a) u w t x

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitMean
