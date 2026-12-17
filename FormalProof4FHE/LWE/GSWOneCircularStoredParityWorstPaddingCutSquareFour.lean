import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareLaw

/-! # At least a quarter of all four-opening trials fail -/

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

theorem fork_lower (G : (Arm) → ℝ) (r : ℝ) (hg : ∀ x y A, r ≤ 𝔼 a, G (arm A x y a)) :
    r ≤ fork G := by
  unfold fork
  conv_lhs => rw [← expectation_const (witness l) r]
  apply Span.mono_E
  intro x
  conv_lhs => rw [← expectation_const (witness l) r]
  apply Span.mono_E
  intro y
  exact Finset.le_expect Finset.univ_nonempty (fun A _ ↦ hg x y A)

theorem fork_comm (G : Bool → (Arm) → ℝ) :
    (𝔼 a, fork (G a)) = fork (fun Y ↦ 𝔼 a, G a Y) := by
  unfold fork
  rw [← exchange]
  apply congrArg (expectation _)
  funext x
  rw [← exchange]
  apply congrArg (expectation _)
  funext y
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun _ _ ↦ Finset.expect_comm _ _ _)

theorem rectangle (hk : 1 ≤ k) (F : TrialRow) (u : Err) :
    1/4 ≤ fork (fun X ↦ fork (fun Y ↦ flag (fails h L F u X Y))) := by
  apply fork_lower
  intro x x' A
  rw [fork_comm]
  apply fork_lower
  intro y y' B
  rw [Finset.expect_comm]
  exact four h L hk F u A B x x' y y'

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
