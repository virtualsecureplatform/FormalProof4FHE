import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenResidual

/-! # Only matrices with few compatible substitutions can contribute nonnegligible recovery -/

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

open Lift.Full.Leakage.Slice.Cycle (scaled)

noncomputable def sparseLoad (T : Finset (Fin N)) (j : Fin N) (p : Plan k)
    (g : MatrixReader k) (m : ℕ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦
      if m * substitutionRate k T j p g C H E e < solvedMass k p j g C H E e
      then solvedMass k p j g C H E e else 0

theorem sparse_sandwich (T : Finset (Fin N)) (j : Fin N) (p : Plan k)
    (g : MatrixReader k) (m : ℕ) :
    residualLoad k T j p g m ≤ sparseLoad k T j p g m ∧
      sparseLoad k T j p g m ≤ hiddenLoad k T j p g := by
  rw [hidden_noise_first]
  constructor
  · apply Span.mono_E
    intro H
    apply Span.mono_E
    intro E
    apply Span.mono_E
    intro e
    apply hidden_mono
    intro C
    unfold residualMass
    split
    · apply max_le
      · unfold solvedMass
        positivity
      apply sub_le_self
      apply mul_nonneg (Nat.cast_nonneg _)
      conv_lhs => rw [← expectation_const secrets (0:ℝ)]
      apply Span.mono_E
      intro u
      split <;> norm_num
    next h => exact max_le le_rfl (sub_nonpos.mpr (le_of_not_gt h))
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply hidden_mono
  intro C
  split
  · exact le_rfl
  unfold solvedMass
  positivity

theorem circular_iff_sparse_substitutions (hl : Hard shorter) (plan : ∀ i, Plan i)
    (sets : ∀ i, Fin (dimension i) → Finset (Fin (dimension i)))
    (hj : ∀ i a, a ∉ sets i a) (P : Polynomial ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ i, MatrixReader i), (∀ i, Reads i (G i) (B.eval i)) →
      ∀ l : ∀ i, Fin (dimension i), negligible (fun i ↦ ENNReal.ofReal
        (sparseLoad i (sets i (l i)) (l i) (plan i) (G i) (P.eval i))) := by
  rw [circular_iff_hidden_load hl plan sets hj]
  constructor
  · intro h B G hg l
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (sparse_sandwich i _ _ _ _ _).2) (h B G hg l)
  intro h B G hg l
  obtain ⟨ε,hε,he⟩ := compatible_uniform hl (feedPoly+B)
    (fun i ↦ sets i (l i)) l (fun i ↦ hj i (l i))
  refine negligible_of_le ?_ (negligible_ofReal_add (h B G hg l) (scaled P hε))
  intro i
  exact ENNReal.ofReal_le_ofReal ((residual_bound i _ _ _ _ (P.eval i) B (hg i) (he i)).trans
    (add_le_add (sparse_sandwich i _ _ _ _ _).1 le_rfl))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
