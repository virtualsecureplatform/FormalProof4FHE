import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareNoise

/-! # Returning to the original helper distribution -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {k : ℕ}
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

local notation "Arm" => (SideKey) × (Packet)
local notation "Witness" => (SubKey) × (Err)
variable {i : {j : Edge k // live k l j}}

variable (h : LayoutFit k l (publicSamples k)) (L : Layout k i)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

theorem ordinary (F : TrialRow) :
    Public.mistake k ρ h i.val (always k F) =
      𝔼 t, 𝔼 B, 𝔼 s, 𝔼 A, localError (i := i) h ρ F (join L (s,t)) (Matrix.of (join L (A,B))) := by
  let G := localError (i := i) h ρ F
  change (𝔼 s, 𝔼 A, G s A) = _
  have hs := Fintype.expect_equiv (join L (α := Bool))
    (fun z ↦ 𝔼 A, G (join L z) A) (fun s ↦ 𝔼 A, G s A) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at hs
  rw [← hs]
  apply Finset.expect_congr rfl
  intro t _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  have hm := Fintype.expect_equiv ((join L (α := Err)).trans Matrix.of)
    (fun z ↦ G (join L (s,t)) (Matrix.of (join L z))) (G (join L (s,t))) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at hm
  exact hm.symm

theorem clean_bound (F : TrialRow) :
    clean (fun Y ↦ clean (fun X ↦ mergedError h L ρ F X Y)) ≤
      Public.mistake k ρ h i.val (always k F) + (fee ρ l + fee ρ l) := by
  rw [ordinary h L]
  let G := fun (t : SideKey) (B : BlockRows) (s : SideKey) (A : BlockRows) ↦
    localError (i := i) h ρ F (join L (s,t)) (Matrix.of (join L (A,B)))
  have hh (t : SideKey) (B : BlockRows) (s : SideKey) (A : BlockRows) :
      expectation thin (fun f ↦ expectation thin (fun e ↦
        mergedError h L ρ F (normal s A e) (normal t B f))) ≤
        G t B s A + (fee ρ l + fee ρ l) := by
    conv_rhs => rw [← expectation_const thin (_+_)]
    apply supported
    intro f hf
    conv_rhs => rw [← expectation_const thin (_+_)]
    exact supported thin (fun e he ↦ smooth_block h L ρ F s t A B e f he hf)
  have hu := Finset.expect_le_expect (s := Finset.univ) (fun t _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun B _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) (fun A _ ↦ hh t B s A))))
  simpa only [G,clean,exchange,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    using hu

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
