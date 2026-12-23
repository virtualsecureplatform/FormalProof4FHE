import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxRecords

/-! # Requiring a full family of successful changes through the sampled secret -/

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

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

open Correction.Affine.Digits.Feedback
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

abbrev Schedule (i : ℕ) :=
  Matrix (Fin (size i)) (Fin (count i)) (ZMod (modulus i)) → Seed i →
    Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i)) → Body i →
      Record i → List (Finset (Fin (dimension i)))

def enoughRoom (r : ℕ) (blocks : Schedule k) :=
  ∀ H C E e b, boxRoom k r (Counts.charge k + k) (blocks H C E e b)

variable (p : Plan k) (f : Guess k) (t d r : ℕ) (blocks : Schedule k)

noncomputable def recordAnswers (H : HType) (C : Seed k) (E : AType) (e : Body k) (b : Record k) :=
  Finset.univ.filter fun s ↦ counts k C s = b ∧
    eligible k p f t d s (countView k H C E e b)

noncomputable def boxRate :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun s ↦
      if richBox k r (blocks H C E e (counts k C s))
        (recordAnswers k p f t d H C E e (counts k C s)) s then 1 else 0

theorem box_le : boxRate k p f t d r blocks ≤ eligibleRate k p f t d := by
  unfold boxRate eligibleRate baseMean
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
  next h => rw [ite_eq_left (Finset.mem_filter.mp (rich_mem k _ _ _ _ h)).2.2]
  split <;> norm_num

theorem box_bound (h : enoughRoom k r blocks) :
    eligibleRate k p f t d ≤ boxRate k p f t d r blocks + (1/2:ℝ)^k := by
  unfold eligibleRate baseMean boxRate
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
  refine le_trans ?_ (rich_average k r _ (h H C E e)
    (recordAnswers k p f t d H C E e) (counts k C))
  apply Span.mono_E
  intro s
  simp only [recordAnswers,Finset.mem_filter,Finset.mem_univ,true_and,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
