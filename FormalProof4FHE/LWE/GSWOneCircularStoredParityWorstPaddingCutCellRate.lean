import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellMean

/-! # A fixed low-digit rotation meeting the average error bound -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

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


local notation "r" => radius l
local notation "U" => ZMod (radius l * radius l)
local notation "Seed" => Fin (count l) → U
attribute [local instance] Rounded.base


noncomputable def averageError (h : Room) (o : Fin n) (F : Plans) :=
  𝔼 s, 𝔼 A, mean k h o F (clear o s) A (binaryEmbed (clear o s) ᵥ* A)

noncomputable def rotatedRisk (hl : 1 ≤ l) (h : Room) (o : Fin n) (F : Plans) (d : Seed) :=
  test smallFlood o (fun s Y ↦ 𝔼 x, flag (miss k h o (plan k hl o F d) s Y x))

theorem select (hl : 1 ≤ l) (h : Room) (o : Fin n) (F : Plans) :
    ∃ d, rotatedRisk k hl h o F d ≤ averageError k h o F + roundingCost l := by
  obtain ⟨d,_,hd⟩ := Finset.exists_min_image Finset.univ (rotatedRisk k hl h o F)
    Finset.univ_nonempty
  refine ⟨d,(Finset.le_expect Finset.univ_nonempty hd).trans ?_⟩
  unfold rotatedRisk test averageError
  rw [Finset.expect_comm,← Finset.expect_const (ι := Secret l) Finset.univ_nonempty (roundingCost l),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  refine le_trans ?_ (add_le_add le_rfl (hazard_le hl (clear o s)))
  let E := ProbComp.sampleIID (count l) (smallFlood.sample l)
  rw [← exchange,← Finset.expect_add_distrib]
  conv_rhs => rw [← expectation_const E (𝔼 A, (mean k h o F (clear o s) A
    (binaryEmbed (clear o s) ᵥ* A) + hazard (clear o s) A))]
  apply supported
  intro e he
  have ht (i) : (mag (e i)).natAbs ≤ radius l :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)
  rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro A _
  rw [complete]
  exact mean_le k hl h o F _ A e ht

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
