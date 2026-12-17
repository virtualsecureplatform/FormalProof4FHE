import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDummyRow

/-! # Exact laws for independent second bodies -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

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
open Rounded.Adaptive (left right)

theorem uniform (o : Fin n) (G : Batch l → ℝ) :
    (𝔼 Y, G Y) = 𝔼 A, 𝔼 b, 𝔼 c, G (pair o A b c) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,refresh o]
  apply Finset.expect_congr rfl
  intro A _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro b _
  symm
  exact Fintype.expect_equiv (Equiv.subLeft b) _ _ (fun _ ↦ rfl)

theorem real (o : Fin n) (s : Secret l) (hs : s o = false) (e : Err)
    (G : Batch l → ℝ) :
    (𝔼 A, G (observation s A e)) =
      𝔼 A, 𝔼 c, G (pair o A (observation s A e).2 c) := by
  rw [refresh o]
  apply Finset.expect_congr rfl
  intro A _
  symm
  refine Fintype.expect_equiv (Equiv.subLeft (observation s A e).2) _ _ ?_
  intro c
  apply congrArg G
  exact Prod.ext rfl (invisible o s hs A _ e).symm

noncomputable def density (o : Fin n) (F : Plans) :=
  𝔼 A, 𝔼 b, 𝔼 c, 𝔼 x, flag ((F x).accept (pair o A b c) = true ∧
    (F x).accept (pair o A c b) = true)

theorem density_eq (o : Fin n) (F : Plans) :
    frequency k o F = density k o F := by
  rw [frequency,uniform o]
  simp only [density,joint,reverse,Bool.and_eq_true]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
