import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotCriterion

/-! # A second moment bound for randomized changes of secret -/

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

abbrev Weights := Secret k → Secret k → ℝ

def mix (K : Weights k) (J : Panel k) : Panel k :=
  fun C t ↦ ∑ u, K t u * J C u

def massSq (K : Weights k) := ∑ u, ∑ t, (K t u)^2

theorem mix_density (K : Weights k) (J : Panel k) (C : CType) (s : Secret k) :
    densityForm k s C (profile k (mix k K J) C) =
      ∑ u, J C u * (∑ t, K t u * pulse k s t C) := by
  change ∑ t, (∑ u, K t u * J C u) * pulse k s t C = _
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem mix_energy (K : Weights k) (J : Panel k) (s : Secret k) :
    (expectation matrices fun C ↦ densityForm k s C (profile k (mix k K J) C))^2 ≤
      (expectation matrices fun C ↦ ‖profile k J C‖^2) * (Q * massSq k K) := by
  let X := fun C ↦ densityForm k s C (profile k (mix k K J) C)
  let g := fun C ↦ ‖profile k J C‖^2
  let d := fun u C ↦ ∑ t, K t u * pulse k s t C
  have hg (C) : g C = ∑ u, (J C u)^2 := by
    simp only [g,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    rfl
  have hp (C) : X C ^ 2 ≤ g C * ∑ u, (d u C)^2 := by
    rw [hg,show X C = _ from mix_density k K J C s]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hz (C) (h : g C = 0) : X C = 0 := by
    have hh := hp C
    rw [h,zero_mul] at hh
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  refine (SearchFiber.cauchy matrices X g (fun _ ↦ sq_nonneg _) hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · trans expectation matrices fun C ↦ ∑ u, (d u C)^2
    · apply Span.mono_E
      intro C
      by_cases h : g C = 0
      · rw [h,div_zero]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)),mul_comm]
      exact hp C
    rw [Span.sum_E _ (fun u C ↦ (d u C)^2),massSq,Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ combination_energy k s (fun t ↦ K t u)
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  exact Span.mono_E _ fun _ ↦ sq_nonneg _

theorem mix_gap (K : Weights k) (J : Panel k) (s : Secret k) :
    gapOf k s (mix k K J)^2 ≤ massSq k K / Dcard * powerOf k J := by
  rw [gapOf,panel_bias,div_pow]
  refine (div_le_div_of_nonneg_right (mix_energy k K J s) (sq_nonneg _)).trans_eq ?_
  rw [powerOf,size_identity]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
