import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeEnergy

/-! # Two-sided control of the paired sampler -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)

theorem twins_upper (J : CType → Secret k → ℝ) (hj : ∀ C s, J C s = 0 ∨ J C s = 1) :
    twins k J ≤ (singleMean k J + singleMean k J) + (1/2:ℝ)^k := by
  let U := fun C s ↦ 1 - J C s
  have hn : singleMean k J + singleMean k U = 1 := by
    simp only [singleMean,← expectation_add,U,add_sub_cancel,expectation_const]
  have ht : twins k J + twins k U ≤ 1 := by
    unfold twins
    conv_rhs => rw [← expectation_const secrets (1:ℝ)]
    rw [← expectation_add]
    apply Span.mono_E
    intro s
    rw [← expectation_add]
    conv_rhs => rw [← expectation_const secrets (1:ℝ)]
    apply Span.mono_E
    intro t
    by_cases he : s = t
    · simp [he]
    rw [ite_eq_right he,ite_eq_right he,← expectation_add]
    conv_rhs => rw [← expectation_const ($ᵗ CType) (1:ℝ)]
    apply Span.mono_E
    intro C
    unfold U
    rcases hj (plant k s t C) s with h|h <;>
      rcases hj (plant k s t C) t with g|g <;> norm_num [h,g]
  have hu := twins_lower k U (fun C s ↦ by unfold U; rcases hj C s with h|h <;> norm_num [h])
  nlinarith [sq_nonneg (singleMean k U - 1)]

abbrev Trial := HType → AType → Body k → CType → Secret k → ℝ

noncomputable def baseline (J : Trial k) :=
  average k fun H E e ↦ singleMean k (J H E e)

noncomputable def paired (J : Trial k) :=
  average k fun H E e ↦ twins k (J H E e)

theorem paired_lower (J : Trial k) (hj : ∀ H E e C s, |J H E e C s| ≤ 1) :
    baseline k J ^ 2 ≤ paired k J + (1/2:ℝ)^k := by
  unfold baseline paired average
  conv_rhs => rhs; rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k)]
  rw [← expectation_add]
  refine (square_mean _ _).trans ?_
  apply Span.mono_E
  intro H
  conv_rhs => rhs; rw [← expectation_const Z ((1/2:ℝ)^k)]
  rw [← expectation_add]
  refine (square_mean _ _).trans ?_
  apply Span.mono_E
  intro E
  conv_rhs => rhs; rw [← expectation_const err ((1/2:ℝ)^k)]
  rw [← expectation_add]
  refine (square_mean _ _).trans ?_
  exact Span.mono_E _ fun e ↦ twins_lower k _ (hj H E e)

theorem paired_upper (J : Trial k) (hj : ∀ H E e C s, J H E e C s = 0 ∨ J H E e C s = 1) :
    paired k J ≤ (baseline k J + baseline k J) + (1/2:ℝ)^k := by
  have h := Span.mono_E ($ᵗ HType) fun H ↦ Span.mono_E Z fun E ↦ Span.mono_E err fun e ↦
    twins_upper k _ (hj H E e)
  simp only [expectation_add,expectation_const] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
