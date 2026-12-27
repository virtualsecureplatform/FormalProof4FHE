import FormalProof4FHE.LWE.GSWOneCircularQuadraticApproximationProjection

/-! # Approximate shift matrices for the full decision game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticApproximation
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticEnergy (centered origin energy)
open QuadraticKernel (Coefficients normSq Fits Approximable)
open NativeSpan (mass applyRow matrix_kernel)
open ResponseEnergy (rate)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "Coeff" => QuadraticKernel.Coefficients k

/-- The error is uniform in both inputs for each mask and averaged with the rank cost. -/
def Good (d : offer) (r : ℕ) (δ : ℝ) :=
  ∃ (U : Mask → Matrix (Fin (count k) → R) (Slot) ℝ) (e : Mask → ℝ),
    (𝔼 A, ((U A).rank:ℝ)) ≤ r ∧ (𝔼 A, (1+Real.sqrt (U A).rank)*e A) ≤ δ ∧
      ∀ A y x, |QuadraticRank.shifted k d A x y - U A y x| ≤ e A

theorem reconstruct (d : offer) (r : ℕ) (δ : ℝ) (h : Good k d r δ) :
    ∃ p : Coeff, normSq k p ≤ r ∧ Fits k d p δ := by
  obtain ⟨U,e,hr,he,hu⟩ := h
  choose p hp hd using fun A ↦ approximate (embed k) (rate k d A) (U A) (δ := e A) (hu A)
  exact ⟨p,(Finset.expect_le_expect fun A _ ↦ hp A).trans hr,fun A ↦ (1+Real.sqrt (U A).rank)*e A,he,hd⟩

theorem available (d : offer) (r : ℕ) (δ : ℝ) :
    ∃ p : Coeff, Good k d r δ → normSq k p ≤ r ∧ Fits k d p δ := by
  by_cases h : Good k d r δ
  · obtain ⟨p,hp⟩ := reconstruct k d r δ h
    exact ⟨p,fun _ ↦ hp⟩
  exact ⟨0,fun hh ↦ (h hh).elim⟩

def Approximates (d : ∀ i, ViewObserver i) :=
  ∀ a : ℕ, ∃ B : Polynomial ℕ, ∀ᶠ i in atTop, Good i (d i) (B.eval i) (QuadraticKernel.error a i)

theorem criterion (d : ∀ i, ViewObserver i) (h : Approximates d) : Approximable d := by
  intro a
  obtain ⟨B,hB⟩ := h a
  choose p hp using fun i ↦ available i (d i) (B.eval i) (QuadraticKernel.error a i)
  exact ⟨B,p,hB.mono fun i hi ↦ hp i hi⟩

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (hr : Approximates d) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) :=
  QuadraticKernel.original hl P d hd (criterion d hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticApproximation
