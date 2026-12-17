import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTree

/-! # Demanding that at least half the correct answers survive all prefix restrictions -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

local notation "halfN" => scale k ^ 5
local notation "Stages" => Fin (scale k ^ 5 - 2*k + 1)

local notation "ordP" => orderedPlan k
local notation "baseCount" => halfN - k
local notation "treeMass" => coreMass k j (prefixSet k) (nextBits k) k ordP
variable (g : MatrixReader k)

noncomputable def branchingEvent (a c : ℝ) (C : CType) (H : HType) (E : AType) (e : Body k) :=
  if solvedMass k ordP j g C H E e ≤ 2 * treeMass g C H E e
    then spreadEvent k T j ordP g baseCount a c C H E e else 0

noncomputable def branchingChance (a c : ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦ branchingEvent k T j g a c C H E e

theorem branching_le (a c : ℝ) :
    branchingChance k T j g a c ≤ spreadChance k T j ordP g baseCount a c := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply hidden_mono
  intro C
  unfold branchingEvent spreadEvent denseEvent
  split_ifs <;> norm_num

theorem branching_point (a c : ℝ) (ha : 0 < a)
    (C : CType) (H : HType) (E : AType) (e : Body k) :
    spreadEvent k T j ordP g baseCount (1/a) c C H E e ≤
      branchingEvent k T j g (1/a) c C H E e +
        (2*a) * (solvedMass k ordP j g C H E e - treeMass g C H E e) := by
  have hn : treeMass g C H E e ≤ solvedMass k ordP j g C H E e :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card (core_subset k (prefixSet k) (nextBits k) k _))) (by positivity)
  have hp := mul_nonneg (show 0 ≤ 2*a by positivity) (sub_nonneg.mpr hn)
  unfold branchingEvent
  split
  · exact le_add_of_nonneg_right hp
  next h =>
    unfold spreadEvent denseEvent
    split
    · split
      next he =>
        have hh := (div_le_iff₀ ha).mp he.2.2
        nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge h) ha]
      simpa using hp
    simpa using hp

theorem branching_bound (hj : j ∉ T) (ht : T.card + depth k ≤ halfN)
    (a c : ℝ) (ha : 0 < a) :
    spreadChance k T j ordP g baseCount (1/a) c ≤
      branchingChance k T j g (1/a) c + (2*a) * ((halfN+1:ℕ) * tagLoss k) := by
  have h : hiddenLoad k T j ordP g - treeLoad k T j g ≤ (halfN+1:ℕ) * tagLoss k :=
    sub_le_iff_le_add'.mpr (tree_bound k T j hj ht g)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ 2*a)))
  rw [spreadChance,branchingChance,hidden_noise_first,treeLoad,coreLoad]
  refine (Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
    hidden_mono k T (fun C ↦ branching_point k T j g a c ha C H E e)).trans_eq ?_
  simp only [hidden_add,hidden_factor,hidden_sub,expectation_add,
    expectation_const_mul,SquaredBias.expectation_sub]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
