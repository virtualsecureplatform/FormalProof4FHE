import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeApproxProtocol

/-! # Recovery averaged over masks and errors at a fixed modular target -/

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

noncomputable def responseAt (f : Guess k) (y : Y) : Panel k := fun C t ↦
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦
    Pr[= true | Affine.Lossy.check k f t (C*H+E) (y ᵥ* H)].toReal

noncomputable def naturalRate (f : Guess k) (y : Y) :=
  Q * expectation matrices fun C ↦ expectation secrets fun t ↦
    if imageOf k C t = y then responseAt k f y C t else 0

noncomputable def freeRate (f : Guess k) (y : Y) := singleMean k (responseAt k f y)

theorem response_range (f : Guess k) (y : Y) (C : CType) (t : Secret k) :
    0 ≤ responseAt k f y C t ∧ responseAt k f y C t ≤ 1 := by
  constructor
  · conv_lhs => rw [← expectation_const ($ᵗ HType) (0:ℝ)]
    apply Span.mono_E
    intro H
    conv_lhs => rw [← expectation_const Z (0:ℝ)]
    exact Span.mono_E Z fun _ ↦ ENNReal.toReal_nonneg
  conv_rhs => rw [← expectation_const ($ᵗ HType) (1:ℝ)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const Z (1:ℝ)]
  apply Span.mono_E
  intro E
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem natural_average (f : Guess k) :
    expectation targets (naturalRate k f) = Affine.Lossy.score k f := by
  have he (C : CType) (t : Secret k) :
      (expectation targets fun y ↦ Q * (if imageOf k C t = y then responseAt k f y C t else 0)) =
        responseAt k f (imageOf k C t) C t := by
    rw [expectation_const_mul,SquaredBias.expectation_uniform_eq_sum_div,
      Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),mul_div_cancel₀ _ (by positivity : Q ≠ 0)]
  unfold naturalRate
  simp only [← expectation_const_mul]
  rw [swap targets matrices]
  simp_rw [swap targets secrets,he]
  simp only [Affine.Lossy.score,Affine.Lossy.game,PartialSearch.event,responseAt,imageOf]
  rw [swap ($ᵗ HType) matrices]
  apply congrArg (expectation _)
  funext C
  rw [swap secrets ($ᵗ HType)]
  apply congrArg (expectation _)
  funext H
  rw [swap secrets Z]

theorem free_average (f : Guess k) :
    expectation targets (freeRate k f) = Pr[= true | Affine.Lossy.Hash.independent k f].toReal := by
  unfold freeRate singleMean responseAt
  simp only [Affine.Lossy.Hash.independent,PartialSearch.event]
  rw [swap targets matrices,swap ($ᵗ HType) matrices]
  apply congrArg (expectation _)
  funext C
  rw [swap targets secrets]
  simp_rw [swap targets ($ᵗ HType),swap targets Z]
  rw [swap secrets ($ᵗ HType)]
  apply congrArg (expectation _)
  funext H
  rw [swap secrets Z]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
