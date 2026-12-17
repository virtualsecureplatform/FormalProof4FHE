import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSpan

/-! # A rank bound using the rarity of acceptance on an ordinary matrix -/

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

abbrev Panel := CType → Secret k → ℝ

noncomputable def profile (J : Panel k) (C : CType) : SpaceV := WithLp.toLp 2 (J C)

noncomputable def panelSpace (J : Panel k) : Submodule ℝ SpaceV :=
  Submodule.span ℝ (Set.range (profile k J))

noncomputable def panelRank (J : Panel k) := Module.finrank ℝ (panelSpace k J)

noncomputable def plantedMean (s : Secret k) (J : Panel k) :=
  expectation secrets fun t ↦ expectation matrices fun C ↦ J (plant k s t C) t

theorem panel_bias (s : Secret k) (J : Panel k) :
    plantedMean k s J - singleMean k J =
      (expectation matrices fun C ↦ densityForm k s C (profile k J C)) / Dcard := by
  rw [singleMean,swap matrices secrets,plantedMean,← SquaredBias.expectation_sub]
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  congr 1
  change _ = expectation matrices (fun C ↦ ∑ t, J C t * pulse k s t C)
  rw [Span.sum_E _ (fun t C ↦ J C t * pulse k s t C)]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [mul_comm (J _ t)]
  exact (pulse_bias k s t (fun C ↦ J C t)).symm

theorem panel_energy (J : Panel k) (hj : ∀ C t, J C t = 0 ∨ J C t = 1) :
    (expectation matrices fun C ↦ ‖profile k J C‖^2) = Dcard * singleMean k J := by
  rw [singleMean,← expectation_const_mul]
  apply congrArg (expectation _)
  funext C
  rw [PiLp.norm_sq_eq_of_L2,SquaredBias.expectation_uniform_eq_sum_div,
    mul_div_cancel₀ _ (by positivity : Dcard ≠ 0)]
  apply Finset.sum_congr rfl
  intro t _
  change ‖J C t‖^2 = J C t
  rcases hj C t with h|h <;> simp [h]

theorem panel_bound (s : Secret k) (J : Panel k) (hj : ∀ C t, J C t = 0 ∨ J C t = 1) :
    (plantedMean k s J - singleMean k J)^2 ≤
      (panelRank k J : ℝ) / Q * singleMean k J := by
  let X : CType → panelSpace k J := fun C ↦ ⟨profile k J C,
    Submodule.subset_span (Set.mem_range_self C)⟩
  have hh := span_energy k s (panelSpace k J) X
  change (expectation matrices fun C ↦ densityForm k s C (profile k J C))^2 ≤
    (expectation matrices fun C ↦ ‖profile k J C‖^2) * ((panelRank k J : ℝ) * Q) at hh
  have he : Dcard = Q^2 := by
    have hn : dimension k = 2 * scale k ^ 5 := by
      simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    simp only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card,
      Nat.cast_pow,Nat.cast_ofNat,hn]
    unfold modulus size
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul]
    ring_nf
  rw [panel_energy k J hj] at hh
  rw [panel_bias,div_pow]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  rw [he]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
