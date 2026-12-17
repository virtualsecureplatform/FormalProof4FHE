import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveVerify

/-! # Same-secret and independent-secret verification experiments -/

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

def residualView (A : AType) (e : Body k) (s : Secret k) : Batch k :=
  (A,binaryEmbed s ᵥ* A + e + signal (native k) (publicSamples k) s)

def attempt (r : Secret k → Secret k) (H : HType) (E : AType) (x : Body k)
    (A : AType) (e : Body k) (s : Secret k) : Finder k :=
  decodeAt k I f tag P out H E x (residualView k A e (r s)) s

noncomputable def experiment (r : Secret k → Secret k) (test : (Secret k → Finder k) → ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun x ↦
    expectation ($ᵗ AType) fun A ↦ expectation err fun e ↦
      test (attempt k I f tag P out r H E x A e)

noncomputable def linked :=
  experiment k I f tag P out id (verifyRate k)

noncomputable def separate :=
  expectation ($ᵗ Secret k) fun t ↦ experiment k I f tag P out (fun _ ↦ t) (verifyRate k)

theorem linked_correct (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j) :
    experiment k I f tag P out id (correctRate k) = adjustedRate k I f (slope k I tag P) := by
  rw [fiber_law k I f tag P out ht]
  unfold experiment
  conv_rhs => rw [swap ($ᵗ CType)]
  apply congrArg (expectation _)
  funext H
  conv_rhs => rw [swap ($ᵗ CType)]
  apply congrArg (expectation _)
  funext E
  conv_rhs => rw [swap ($ᵗ CType)]
  apply congrArg (expectation _)
  funext x
  simp only [byCode,advice,freeze_score]
  conv_rhs => rw [swap ($ᵗ CType)]; arg 2; ext s; rw [swap ($ᵗ CType)]
  conv_rhs => rw [swap ($ᵗ Secret k)]
  apply congrArg (expectation _)
  funext A
  conv_rhs => rw [swap ($ᵗ Secret k)]; arg 2; ext C; rw [swap ($ᵗ Secret k)]
  conv_rhs => rw [swap ($ᵗ CType)]
  rfl

theorem experiment_bounds (r : Secret k → Secret k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    experiment k I f tag P out r (correctRate k) ≤ experiment k I f tag P out r (verifyRate k) ∧
    experiment k I f tag P out r (verifyRate k) ≤
      experiment k I f tag P out r (correctRate k) + peak k ((feedPoly+B).eval k) := by
  have h (H : HType) (E : AType) (x : Body k) (A : AType) (e : Body k) :=
    check_bounds k (attempt k I f tag P out r H E x A e) (fun s ↦
      decode_gates k I f tag P out H E x (residualView k A e (r s)) s B hf)
  have hl := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err fun x ↦
    Span.mono_E ($ᵗ AType) fun A ↦ Span.mono_E err fun e ↦ (h H E x A e).1
  have hu := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err fun x ↦
    Span.mono_E ($ᵗ AType) fun A ↦ Span.mono_E err fun e ↦ (h H E x A e).2
  simpa only [experiment,expectation_add,expectation_const] using And.intro hl hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
