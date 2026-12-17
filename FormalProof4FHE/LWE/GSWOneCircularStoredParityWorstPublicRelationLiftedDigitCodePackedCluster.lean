import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedCell

/-! # Simultaneous success in a single record after arbitrary leakage -/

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

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

variable {α : Type} [Fintype α]

abbrev Labeler (j : ℕ) (β : Type) :=
  Matrix (Fin (size j)) (Fin (count j)) (ZMod (modulus j)) → Seed j →
    Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (modulus j)) → Body j → Secret j → β

variable (p : Plan k) (f : Guess k) (t d : ℕ) (ℓ : Labeler k α) (b : ℕ)

noncomputable def clusterRate :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦
      let ok := fun s ↦ eligible k p f t d s (countView k H C E e (counts k C s))
      expectation secrets fun s ↦
        if ok s ∧ b < (sameCell k C (ℓ H C E e) ok s).card then (1:ℝ) else 0

omit [Fintype α] in
theorem cluster_le :
    clusterRate k p f t d ℓ b ≤ eligibleRate k p f t d := by
  unfold clusterRate eligibleRate baseMean
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro s
  dsimp only
  split
  next h => rw [ite_eq_left h.1]
  split <;> norm_num

theorem cluster_bound
    (hb : 2^Counts.charge k * Fintype.card α * b * 2^k ≤ Fintype.card (Secret k)) :
    eligibleRate k p f t d ≤ clusterRate k p f t d ℓ b + (1/2:ℝ)^k := by
  unfold eligibleRate baseMean clusterRate
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k),← expectation_add]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const (seeds k) ((1/2:ℝ)^k),← expectation_add]
  apply Span.mono_E
  intro C
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k),← expectation_add]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k),← expectation_add]
  apply Span.mono_E
  intro e
  let ok := fun s ↦ eligible k p f t d s (countView k H C E e (counts k C s))
  refine le_trans ?_ (add_le_add le_rfl (cell_rare k C (ℓ H C E e) ok b hb))
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  change (if ok s then (1:ℝ) else 0) ≤
    (if ok s ∧ b < (sameCell k C (ℓ H C E e) ok s).card then 1 else 0) +
    (if ok s ∧ (sameCell k C (ℓ H C E e) ok s).card ≤ b then 1 else 0)
  by_cases h : ok s
  · rcases le_or_gt (sameCell k C (ℓ H C E e) ok s).card b with he|he
    · simp [h,he,not_lt.mpr he]
    · simp [h,he,not_le.mpr he]
  simp [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
