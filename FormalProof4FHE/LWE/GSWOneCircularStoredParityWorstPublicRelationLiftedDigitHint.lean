import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitSyndrome

/-! # Inverting an independent uniform syndrome with one correlated observation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size_eq)

open Disclosure.Selective (codeWires feedPoly extractPoly decodeAt)
local notation "liftBits" => fun A : Mat ↦ embedRows k (bits k A)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "Ct" => Matrix (Fin N) DD R

local notation "RangeY" => Fin D → R
local notation "Key" => Mat × RangeY
local notation "coinsA" => ($ᵗ Mat)

noncomputable def hintScore (f : Guess k) (A : Mat) (s : Secret k) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    if syndrome k A (output k f H (bits k A) E e s) = syndrome k A s then (1:ℝ) else 0

/-- Draw the matrix and target independently. An empty fiber scores zero.
Otherwise average over a uniform binary preimage and the observation coins. -/
noncomputable def assistedRate (f : Guess k) :=
  expectation ($ᵗ Key) (conditional k (hintScore k f))

theorem abs_mean {α : Type} [Fintype α] (p : ProbComp α) {g : α → ℝ}
    (h : ∀ x, |g x| ≤ 1) : |expectation p g| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · conv_lhs => rw [← expectation_const p (-1:ℝ)]
    exact Span.mono_E _ fun x ↦ (abs_le.mp (h x)).1
  conv_rhs => rw [← expectation_const p (1:ℝ)]
  exact Span.mono_E _ fun x ↦ (abs_le.mp (h x)).2

theorem hint_range (f : Guess k) (A : Mat) (s : Secret k) : |hintScore k f A s| ≤ 1 := by
  apply abs_mean
  intro H
  apply abs_mean
  intro E
  apply abs_mean
  intro e
  split <;> norm_num

theorem hint_identity (f : Guess k) :
    expectation (hashed (syndrome k)) (conditional k (hintScore k f)) =
      packedRate k (aligned k f) + badRate k f := by
  rw [conditional_law,← expectation_congr_evalDist (uniform_matrix k),expectation_map,
    ← exact_average]
  unfold hintScore
  simp only [bits_pack,oneView,badRate,← expectation_add]
  simp_rw [swap secrets ($ᵗ HType)]
  rw [swap (seeds k) ($ᵗ HType)]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext C
  rw [swap secrets Z]
  apply congrArg (expectation _)
  funext E
  rw [swap secrets err]
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext s
  trans (if sameHash k C s (output k f H C E e s) then (1:ℝ) else 0)
  · exact if_congr Iff.rfl rfl rfl
  change (if sameHash k C s (output k f H C E e s) then (1:ℝ) else 0) =
    (if output k f H C E e s = s then (1:ℝ) else 0) + bad k f H C E e s
  by_cases h : output k f H C E e s = s
  · simp [bad,h,sameHash]
  simp [bad,h]

theorem bad_nn (f : Guess k) : 0 ≤ badRate k f := by
  unfold badRate
  conv_lhs => rw [← expectation_const ($ᵗ HType) (0:ℝ)]
  apply Span.mono_E
  intro H
  conv_lhs => rw [← expectation_const (seeds k) (0:ℝ)]
  apply Span.mono_E
  intro C
  conv_lhs => rw [← expectation_const Z (0:ℝ)]
  apply Span.mono_E
  intro E
  conv_lhs => rw [← expectation_const err (0:ℝ)]
  apply Span.mono_E
  intro e
  conv_lhs => rw [← expectation_const secrets (0:ℝ)]
  apply Span.mono_E
  intro s
  simp only [bad]
  split <;> norm_num

theorem hint_bound (f : Guess k) :
    |packedRate k (aligned k f) - assistedRate k f| ≤
      (targetLoss k + targetLoss k) + badRate k f := by
  have ht := target_bound k _ (conditional_range k _ (hint_range k f))
  rw [hint_identity] at ht
  unfold assistedRate
  rw [abs_le] at ht ⊢
  constructor <;> linarith [bad_nn k f]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
