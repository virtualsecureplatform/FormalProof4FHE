import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenCover

/-! # Counting all substitutions in the secret-dependent GSW shift -/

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

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))
  (p : Plan k) (g : MatrixReader k)

noncomputable def substitutionRate (C : CType) (H : HType) (E : AType) (e : Body k) :=
  expectation secrets fun u ↦
    if completable k T j C (g (matrixInput k p j C u H E e)) then (1:ℝ) else 0

theorem substitution_mean (H : HType) (E : AType) (e : Body k) (B : Polynomial ℕ)
    (hg : Reads k g (B.eval k)) {ε : ℝ}
    (h : ∀ f, SmallFinder k f ((feedPoly+B).eval k) → compatibleRate k T j f ≤ ε) :
    hiddenMean k T (fun C ↦ substitutionRate k T j p g C H E e) ≤ ε := by
  unfold substitutionRate
  rw [swap_hidden]
  conv_rhs => rw [← expectation_const secrets ε]
  apply Span.mono_E
  intro u
  exact h _ (trial_finder k p j u g H E e B hg)

noncomputable def residualMass (m : ℕ) (C : CType) (H : HType) (E : AType) (e : Body k) :=
  max 0 (solvedMass k p j g C H E e - m * substitutionRate k T j p g C H E e)

noncomputable def residualLoad (m : ℕ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦ residualMass k T j p g m C H E e

theorem residual_le (m : ℕ) :
    residualLoad k T j p g m ≤ hiddenLoad k T j p g := by
  rw [hidden_noise_first]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply hidden_mono
  intro C
  apply max_le
  · unfold solvedMass
    positivity
  apply sub_le_self
  apply mul_nonneg (Nat.cast_nonneg _)
  conv_lhs => rw [← expectation_const secrets (0:ℝ)]
  apply Span.mono_E
  intro u
  split <;> norm_num

theorem residual_bound (m : ℕ) (B : Polynomial ℕ) (hg : Reads k g (B.eval k))
    {ε : ℝ} (h : ∀ f, SmallFinder k f ((feedPoly+B).eval k) → compatibleRate k T j f ≤ ε) :
    hiddenLoad k T j p g ≤ residualLoad k T j p g m + m * ε := by
  rw [hidden_noise_first,residualLoad]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ HType) ((m:ℝ)*ε)]
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  conv_rhs => rhs; rw [← expectation_const Z ((m:ℝ)*ε)]
  rw [← expectation_add]
  apply Span.mono_E
  intro E
  conv_rhs => rhs; rw [← expectation_const err ((m:ℝ)*ε)]
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (substitution_mean k T j p g H E e B hg h) (Nat.cast_nonneg _)))
  rw [← hidden_factor,← hidden_add]
  apply hidden_mono
  intro C
  exact sub_le_iff_le_add.mp (le_max_right _ _)

theorem residual_formula (m : ℕ) (C : CType) (H : HType) (E : AType) (e : Body k) :
    residualMass k T j p g m C H E e = max 0
      (((solvedVectors k p j g C H E e).card : ℝ) / Q -
        m * (((Finset.univ.filter fun u ↦
          completable k T j C (g (matrixInput k p j C u H E e))).card : ℝ) / Q^2)) := by
  rw [residualMass,solvedMass,substitutionRate,SquaredBias.expectation_uniform_eq_sum_div,
    size_identity,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
