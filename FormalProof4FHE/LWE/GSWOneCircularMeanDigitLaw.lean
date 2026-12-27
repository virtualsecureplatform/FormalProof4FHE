import FormalProof4FHE.LWE.GSWOneCircularLocalAverageApproximation

/-! # The local law for a marked digit of a fresh key -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MeanDigit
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

/-! ## The local distribution for a digit comparison -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k)))
local notation "Tables" => HelperEntropy.Observation k → NativeHints.Label k U →
  (Fin (dimension k) → ZMod (modulus k)) → Bits (dimension k) →
  Bits (dimension k) → Bits (dimension k) → ℝ

variable (D : ViewObserver k) (σ : Equiv.Perm (Fin (count k))) (c : Fin (count k)) (l : ℕ)

noncomputable def offset (y : RingK) : Draw :=
  fun s ↦ displaced k σ c U s + origin k + (0,Pi.single c y)

noncomputable def base (y : RingK) (X : Obs) (a : Label k U) : Obs :=
  X + origin k + (0,Pi.single c y) + (-outside k σ c U a,0)

noncomputable def data (y : RingK) : Tables :=
  fun X a u w ↦ matrix k D σ c U l (base k U σ c y X a) u w

theorem draws (y v : RingK) (X : Obs) (u : V) (s w x : Ks) :
    board k D c l (offset k U σ c y) (X + (0,Pi.single c v)) u s (mix U x w) =
      data k U D σ c l (y+v) X (record k U s) u w (cut U s) x := by
  unfold data base
  rw [← LocalPanels.local_eq]
  unfold board
  dsimp only [offset]
  refine congrArg (fun Z ↦ entry k D c l Z u (mix U x w)) ?_
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Pi.single_add] <;> abel

theorem model (d : ℕ) (y v : RingK) :
    (𝔼 s, |probe s (fun x ↦ DigitPanel.model k D c l d s (offset k U σ c y s) x v)|) ≤
      localMean k U d (fun X a u w t ↦ |probe t (data k U D σ c l (y+v) X a u w t)|) := by
  unfold localMean LocalAverage.mean
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [DigitPanel.recover]
  refine (abs_mean _ _).trans ?_
  refine Mini.Remix.Roll.Wet.supported _ fun F _ ↦ ?_
  refine (Finset.abs_expect_le _ _).trans ?_
  refine Finset.expect_le_expect fun u _ ↦ ?_
  refine (LocalAverage.part U s _).trans ?_
  simp only [draws,le_refl]

def Test (d : ℕ) (δ : ℝ) :=
  ∀ y, LocalAverage.Fits k U d (data k U D σ c l y) δ

theorem average (d : ℕ) (hu : reserve k d ≤ U.card) {δ : ℝ}
    (h : Test k U D σ c l d δ) (y v : RingK) :
    (𝔼 s, |probe s (fun x ↦ DigitPanel.model k D c l d s (offset k U σ c y s) x v)|) ≤
      δ + Half :=
  (model k U D σ c l d y v).trans (LocalAverage.estimate k U d hu (h _))

end

/-! ## The marked digit in the original fresh experiment -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "RingK" => ZMod (modulus k)
local notation "high" => NativeHints.upperPart k Finset.univ

variable (U : Finset (Fin (dimension k)))

variable (D : ViewObserver k) (σ : Equiv.Perm (Fin (count k))) (c : Fin (count k)) (l : ℕ)

theorem layer_bound {d : ℕ} (hu : reserve k d ≤ U.card) {ε δ : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Test k U D σ c l d δ) (y : RingK) :
    (𝔼 s, |layer k l (rate k D c s (displaced k σ c U s + origin k)) y|) ≤
      (ε + δ + Half) + (ε + δ + Half) := by
  simp_rw [RowColumn.high k D c l _ _ y]
  refine DigitPanel.difference k D c l (offset k U σ c y) fun v ↦ ?_
  let Z := offset k U σ c y
  have ht (s : Ks) :
      |probe s (fun x ↦ randomize k D c l s (Z s) x v)| ≤
      ε + |probe s (fun x ↦ DigitPanel.model k D c l d s (Z s) x v)| := by
    refine RowColumn.continuity k s _ _ fun x ↦ ?_
    unfold randomize DigitPanel.model
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hc s _)
  refine (Finset.expect_le_expect (fun s _ ↦ ht s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,add_assoc]
  exact add_le_add le_rfl (average k U D σ c l d hu h y v)

theorem digit {d : ℕ} (hu : reserve k d ≤ U.card) {ε δ : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Test k U D σ c l d δ) (y : RingK) :
    (𝔼 s, |layer k l (marked k D (origin k) σ c s) y|) ≤
      (ε + δ + Half) + (ε + δ + Half) := by
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) (layer_bound k U D σ c l hu hc h y)
  by_cases hz : high s c = 0
  · rw [PanelBlock.zero k D (origin k) σ c s l y hz,abs_zero]
    exact abs_nonneg _
  have heq : marked k D (origin k) σ c s =
      rate k D c s (displaced k σ c U s + origin k) := by
    funext v
    rw [marked,ite_eq_right hz,LocalPanels.restored k D σ c U s (origin k) v]
  rw [heq]

theorem exact_test {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ X u w, energy (matrix k D σ c U l X u w) ≤ (2:ℝ)^free k d U) :
    Test k U D σ c l d δ :=
  fun _ ↦ LocalAverage.exact_fit k U d hδ fun _ _ _ _ ↦ h _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.MeanDigit
