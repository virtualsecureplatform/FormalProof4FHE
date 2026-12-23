import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeMeanRank

/-! # Squared approximation error under the ordinary matrix distribution -/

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

noncomputable def powerOf (J : Panel k) :=
  (expectation matrices fun C ↦ ‖profile k J C‖^2) / Q

noncomputable def gapOf (s : Secret k) (J : Panel k) :=
  plantedMean k s J - singleMean k J

theorem power_nonneg (J : Panel k) : 0 ≤ powerOf k J := by
  apply div_nonneg _ (by positivity)
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  exact Span.mono_E _ fun _ ↦ sq_nonneg _

theorem supported_power (s : Secret k) (J : Panel k) (hj : BitPanel k J)
    (hs : SupportedOn k s J) : powerOf k J = plantedMean k s J := by
  rw [powerOf,panel_energy k J hj,planted_scaling k s J hj hs,size_identity]
  field_simp

theorem gap_power (s : Secret k) (J : Panel k) (U : Directions k)
    (h : ∀ C, profile k J C ∈ U) :
    gapOf k s J ^ 2 ≤ (Module.finrank ℝ U : ℝ) / Dcard * powerOf k J := by
  let X : CType → U := fun C ↦ ⟨_,h C⟩
  have hh := span_energy k s U X
  rw [gapOf,panel_bias,div_pow]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  change (expectation matrices fun C ↦ ‖profile k J C‖^2) * _ / _ = _
  rw [powerOf,size_identity]
  field_simp

theorem gap_unrestricted (s : Secret k) (J : Panel k) :
    gapOf k s J ^ 2 ≤ powerOf k J := by
  have h := gap_power k s J ⊤ (fun C ↦ Submodule.mem_top)
  rw [finrank_top,finrank_euclideanSpace,div_self (by positivity : Dcard ≠ 0),one_mul] at h
  exact h

theorem gap_split (s : Secret k) (J : Panel k) (U : Directions k) :
    gapOf k s J = gapOf k s (projected k U J) + gapOf k s (remainder k U J) := by
  unfold gapOf plantedMean singleMean remainder
  simp only [SquaredBias.expectation_sub]
  ring

theorem projected_power (J : Panel k) (U : Directions k) :
    powerOf k (projected k U J) ≤ powerOf k J := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ Q)
  exact Span.mono_E matrices fun C ↦ pow_le_pow_left₀ (norm_nonneg _)
    (U.norm_orthogonalProjectionOnto_apply_le (profile k J C)) 2

theorem error_power (J : Panel k) (U : Directions k) (Y' : Panel k)
    (hy : ∀ C, profile k Y' C ∈ U) :
    powerOf k (remainder k U J) ≤ powerOf k (J - Y') := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ Q)
  apply Span.mono_E
  intro C
  change ‖profile k J C - U.starProjection (profile k J C)‖^2 ≤
    ‖profile k J C - profile k Y' C‖^2
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Submodule.starProjection_minimal]
  exact ciInf_le (f := fun x : U ↦ ‖profile k J C - x.val‖)
    ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩ (⟨_,hy C⟩ : U)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
