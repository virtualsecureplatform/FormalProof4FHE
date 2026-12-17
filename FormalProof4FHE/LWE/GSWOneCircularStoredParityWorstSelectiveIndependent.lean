import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveLink

/-! # The independent-secret experiment has negligible acceptance -/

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


theorem nonneg_mean {Y : Type} [Fintype Y] (p : ProbComp Y) {v : Y → ℝ} (h : ∀ y, 0 ≤ v y) :
    0 ≤ expectation p v := by
  rw [← expectation_const p 0]
  exact Span.mono_E p h

theorem separate_bounds [Fintype U] {u : ℕ} (hu : Fintype.card U ≤ 2^u)
    (hr : u+k ≤ scale k^5) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    0 ≤ separate k I f tag P out ∧
    separate k I f tag P out ≤ (1/2:ℝ)^k + peak k ((feedPoly+B).eval k) := by
  constructor
  · unfold separate experiment verifyRate
    repeat' (apply nonneg_mean; intro)
    split <;> norm_num
  unfold separate
  conv_rhs => rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k + peak k ((feedPoly+B).eval k))]
  apply Span.mono_E
  intro t
  refine (experiment_bounds k I f tag P out (fun _ ↦ t) B hf).2.trans (add_le_add ?_ le_rfl)
  unfold experiment correctRate
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro x
  conv_rhs => rw [← expectation_const ($ᵗ AType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro A
  conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro e
  conv_rhs => rw [← expectation_const ($ᵗ CType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro C
  have hb := penalty k (h := 0) hu (by simpa using hr)
  rw [pow_zero,Nat.cast_one,mul_one] at hb
  exact (fixed_guess k (code k tag C) (fun y ↦ f (save (fill k I
    (C*H+E - P y.2) ((y.1 ᵥ* H) + (x + out y.2)) (residualView k A e t))))).trans hb

noncomputable def linkGap :=
  |linked k I f tag P out - separate k I f tag P out|

theorem gap_bounds [Fintype U] {u : ℕ} (hu : Fintype.card U ≤ 2^u)
    (hr : u+k ≤ scale k^5) (B : Polynomial ℕ) (hf : Fits k f (B.eval k))
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j) :
    |linkGap k I f tag P out - adjustedRate k I f (slope k I tag P)| ≤
      (1/2:ℝ)^k + peak k ((feedPoly+B).eval k) := by
  obtain ⟨hn,hs⟩ := separate_bounds k I f tag P out hu hr B hf
  have h := experiment_bounds k I f tag P out id B hf
  rw [linked_correct k I f tag P out ht] at h
  have ha : 0 ≤ adjustedRate k I f (slope k I tag P) := ENNReal.toReal_nonneg
  have hp : 0 ≤ (1/2:ℝ)^k := by positivity
  unfold linkGap linked
  rw [abs_le]
  cases le_total (experiment k I f tag P out id (verifyRate k)) (separate k I f tag P out) with
  | inl hle => rw [abs_of_nonpos (sub_nonpos.mpr hle)]; constructor <;> linarith
  | inr hle => rw [abs_of_nonneg (sub_nonneg.mpr hle)]; constructor <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
