import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveBitSecurity

/-! # Predicting a bit omitted from the residual controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



local notation "M" => count k
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)
variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)



local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "Z" => matrixErrorSampler N M (narrow k)


open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (transformTranscript flip)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable (i : Fin (dimension k)) (c : Bool)

def pinned (s : Secret k) := Function.update s i c

theorem pinned_independent (s : Secret k) :
    pinned k i c (switchBit k i s) = pinned k i c s := by
  funext j
  by_cases h : j = i <;> simp [pinned,switchBit,h]

/-- Predict c on an accepted hash match and the opposite bit otherwise.
The payoff is the increase in success over always predicting the opposite bit. -/
noncomputable def gainRate (L : Secret k → Finder k) :=
  expectation ($ᵗ CType) fun C ↦ expectation blind fun s ↦
    if binaryEmbed (L s C) ᵥ* C = binaryEmbed s ᵥ* C then
      (if s i = c then (1:ℝ) else -1) else 0

noncomputable def pinnedGain :=
  experiment k I f tag P out (pinned k i c) (gainRate k i c)

theorem pinned_sum :
    pinnedGain k I f tag P out i false + pinnedGain k I f tag P out i true +
      experiment k I f tag P out (switchBit k i) (verifyRate k) =
    linked k I f tag P out := by
  unfold pinnedGain linked experiment gainRate verifyRate
  simp only [← expectation_add]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext x
  apply congrArg (expectation _)
  funext A
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext C
  apply congrArg (expectation _)
  funext s
  have he : pinned k i (s i) s = s := Function.update_eq_self _ _
  have hn : pinned k i (!s i) s = switchBit k i s := by
    funext j
    by_cases h : j = i <;> simp [switchBit,pinned,h]
  simp only [attempt,id_eq]
  cases hs : s i <;> simp only [hs,Bool.not_false,Bool.not_true] at he hn <;>
    simp [he,hn] <;> split_ifs <;> simp_all

theorem pinned_upper :
    pinnedGain k I f tag P out i c ≤ linked k I f tag P out := by
  unfold pinnedGain linked experiment gainRate verifyRate
  repeat' (apply Span.mono_E; intro)
  rename_i s
  by_cases h : s i = c
  · have he : pinned k i c s = s := by rw [← h]; exact Function.update_eq_self _ _
    simp only [attempt,id_eq,h,he,ite_true]
    exact le_rfl
  simp only [ite_eq_right h]
  split_ifs <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
