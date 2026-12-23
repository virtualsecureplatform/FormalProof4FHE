import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelLoad

/-! # Correct guesses from single-coordinate mask shifts -/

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



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Digits.Feedback (column)

theorem one_bit (p : Plan k) (j : Fin N) (C : CType) (H : HType) (E : AType) (e : Body k)
    (l : Fin M) :
    ∃ i : Fin N, ∀ s t : Secret k, s i = t i →
      ∀ a, matrixInput k p j C s H E e a l = matrixInput k p j C t H E e a l := by
  have h : ∃ i : Fin N, ∀ s t : Secret k, s i = t i →
      ∀ a, delta k p s a l = delta k p t a l := by
    simp only [Affine.Digits.Feedback.delta,Matrix.of_apply]
    cases shape (native k) N pub l with
    | zero => exact ⟨j,fun _ _ _ _ ↦ rfl⟩
    | linear a => exact ⟨j,fun _ _ _ _ ↦ rfl⟩
    | quadratic a b =>
      cases p l
      · exact ⟨a,fun s t h i ↦ by simp only [column,Bool.false_eq_true,ite_false,h]⟩
      exact ⟨b,fun s t h i ↦ by simp only [column,ite_true,h]⟩
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun s t he a ↦ ?_⟩
  simp only [matrixInput,Matrix.sub_apply,Matrix.add_apply,hi s t he]

noncomputable def solvedVectors (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) :=
  (side k j true).filter fun t ↦ imageOf k C t = 0 ∧ g (matrixInput k p j C t H E e) = t

theorem load_count (p : Plan k) (j : Fin N) (g : MatrixReader k) :
    kernelLoad k p j g = expectation matrices fun C ↦
      expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
        ((solvedVectors k p j g C H E e).card : ℝ) / Q := by
  apply congrArg (expectation matrices)
  funext C
  let S := (side k j true).filter fun t ↦ imageOf k C t = 0
  let J := fun (t : Secret k) (H : HType) (E : AType) (e : Body k) ↦
    if g (matrixInput k p j C t H E e) = t then (1:ℝ) else 0
  have he (H E e) : ((solvedVectors k p j g C H E e).card : ℝ) / Q =
      (1/Q) * ∑ t ∈ S, J t H E e := by
    simp only [S,J,← Finset.sum_filter,Finset.filter_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,one_div,inv_mul_eq_div,solvedVectors]
  simp_rw [he,expectation_const_mul]
  rw [← Finset.sum_filter]
  apply congrArg (fun x : ℝ ↦ (1/Q)*x)
  simp only [trialValue,J,expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_comm]

theorem label_count (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k)
    (tag : Secret k → Label)
    (h : ∀ s ∈ solvedVectors k p j g C H E e, ∀ t ∈ solvedVectors k p j g C H E e,
      tag s = tag t → g (matrixInput k p j C s H E e) = g (matrixInput k p j C t H E e)) :
    (solvedVectors k p j g C H E e).card ≤ capacity k := by
  rw [← Fintype.card_fin (capacity k),← Finset.card_univ]
  apply Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _)
  intro s hs t ht he
  exact (Finset.mem_filter.mp hs).2.2.symm.trans
    ((h s hs t ht he).trans (Finset.mem_filter.mp ht).2.2)

theorem load_small (p : Plan k) (j : Fin N) (g : MatrixReader k)
    (h : ∀ C H E e, (solvedVectors k p j g C H E e).card ≤ capacity k) :
    kernelLoad k p j g ≤ (1/2:ℝ)^k := by
  rw [load_count]
  conv_rhs => rw [← expectation_const matrices ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro e
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h C H E e)) (by positivity)).trans
    (capacity_ratio k)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
