import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTagPlan

/-! # Exact joint acceptance under both experiments -/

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

variable (k : ℕ)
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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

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

local notation "Rows" => (Fin (dimension l) → T) → Batch l → Equation k

theorem accepts_pair (o : Fin n) (F : Rows) (x : Vec) (A : Pad l) (b c : Err) :
    (build k o F x).accept (pair o A b c) = different b c := by
  simp only [build,reverse]
  rfl

theorem accepts_both (o : Fin n) (F : Rows) (x : Vec) (A : Pad l) (b c : Err) :
    joint k o (build k o F x) (pair o A b c) = different b c := by
  rw [joint,reverse,accepts_pair,accepts_pair]
  unfold different
  cases mark b <;> cases mark c <;> rfl

theorem fixed_half (o : Fin n) (F : Rows) (x : Vec) (A : Pad l) (b : Err) :
    (𝔼 c, flag (joint k o (build k o F x) (pair o A b c) = true)) = 1/2 := by
  simp only [accepts_both,half]

theorem density_half (o : Fin n) (F : Rows) : density k o (build k o F) = 1/2 := by
  have he (b c : Err) : (different b c = true ∧ different c b = true) =
      (different b c = true) := by
    unfold different
    cases mark b <;> cases mark c <;> simp
  simp only [density,accepts_pair,he,Finset.expect_const Finset.univ_nonempty,half]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
