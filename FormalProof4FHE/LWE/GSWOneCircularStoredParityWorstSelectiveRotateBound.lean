import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveRotate

/-! # A uniform bound for retargeting the residual verification experiment -/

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

theorem experiment_score (r : Secret k → Secret k) :
    experiment k I f tag P out r (correctRate k) =
    expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun x ↦
    expectation ($ᵗ CType) fun C ↦ expectation blind fun s ↦
      score k (aim k (freeze k I f (C*H+E - P (tag s))
        (((binaryEmbed s ᵥ* C) ᵥ* H) + (x + out (tag s)))) s (r s)) (r s) := by
  unfold experiment correctRate
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext x
  conv_rhs => simp only [frozen_aim]
  conv_rhs => rw [swap ($ᵗ CType)]; arg 2; ext s; rw [swap ($ᵗ CType)]
  conv_rhs => rw [swap blind]
  apply congrArg (expectation _)
  funext A
  conv_rhs => rw [swap blind]; arg 2; ext C; rw [swap blind]
  conv_rhs => rw [swap ($ᵗ CType)]
  rfl

theorem avg_close {Y : Type} [Fintype Y] (p : ProbComp Y) {l r : Y → ℝ} {d : ℝ}
    (h : ∀ y, |l y - r y| ≤ d) :
    |expectation p l - expectation p r| ≤ d := by
  have h1 := Span.mono_E p fun y ↦ (sub_le_iff_le_add.mp (abs_le.mp (h y)).2)
  have h2 := Span.mono_E p fun y ↦ (le_sub_iff_add_le.mp (abs_le.mp (h y)).1)
  simp only [expectation_add,expectation_const] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem rotate_correct (b : Secret k) (r : Secret k → Secret k) :
    |experiment k I f tag P out (flip b ∘ r) (correctRate k) -
      experiment k I (rotateResidual k I f b) tag P out r (correctRate k)| ≤ loss k := by
  rw [experiment_score,experiment_score]
  apply avg_close; intro H
  apply avg_close; intro E
  apply avg_close; intro x
  apply avg_close; intro C
  apply avg_close; intro s
  exact frozen_rotate k I f b _ _ _ _

open IntervalCover.Circuit.Gates (gatePoly)
noncomputable def rotationLoss (B : Polynomial ℕ) :=
  Worst.error k + peak k ((feedPoly+B).eval k) + peak k ((feedPoly+(gatePoly 0 B + 1)).eval k)

theorem rotate_verify (B : Polynomial ℕ) (hf : Fits k f (B.eval k))
    (b : Secret k) (r : Secret k → Secret k) :
    |experiment k I f tag P out (flip b ∘ r) (verifyRate k) -
      experiment k I (rotateResidual k I f b) tag P out r (verifyRate k)| ≤ rotationLoss k B := by
  have hx := experiment_bounds k I f tag P out (flip b ∘ r) B hf
  have hy := experiment_bounds k I _ tag P out r _ (rotate_size k I f b B hf)
  have hz := abs_le.mp (rotate_correct k I f tag P out b r)
  have hn : (0:ℝ) ≤ (1/2:ℝ)^k := by positivity
  unfold rotationLoss Worst.error
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hn]

theorem rotation_small (hl : Hard depth) (B : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (rotationLoss j B)) :=
  negligible_ofReal_add (negligible_ofReal_add Worst.error_small (peak_small hl _)) (peak_small hl _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
