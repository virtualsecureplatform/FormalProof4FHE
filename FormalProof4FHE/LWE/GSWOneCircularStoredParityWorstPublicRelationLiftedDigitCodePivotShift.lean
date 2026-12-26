import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotSampler

/-! # Bounding planted success by translations of the decoder alone -/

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

def translated (v : Y) (J : Panel k) (j : Fin N) : Panel k :=
  fun C ↦ J (C - adjust k (blank k) j v)

theorem forced_le_sum (v : Y) (J : Panel k) (hn : ∀ C t, 0 ≤ J C t) :
    forcedMean k v J ≤ ∑ j, plantedMean k (blank k) (translated k v J j) := by
  unfold forcedMean plantedMean
  rw [← Span.sum_E secrets (fun j t ↦ expectation matrices fun C ↦
    translated k v J j (plant k (blank k) t C) t)]
  apply Span.mono_E
  intro t
  rw [← Span.sum_E matrices (fun j C ↦ translated k v J j (plant k (blank k) t C) t)]
  split
  · conv_lhs => rw [← expectation_const matrices (0:ℝ)]
    exact Span.mono_E _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hn _ _
  next h =>
    obtain ⟨l,hl⟩ := Function.ne_iff.mp h
    have hp : (pivots k (blank k) t).Nonempty :=
      ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
    apply Span.mono_E
    intro C
    simp only [forceTarget,correction,dite_eq_left hp]
    exact Finset.single_le_sum
      (f := fun j ↦ translated k v J j (plant k (blank k) t C) t)
      (fun _ _ ↦ hn _ _) (Finset.mem_univ ((pivots k (blank k) t).min' hp))

theorem translated_mean (v : Y) (J : Panel k) (j : Fin N) :
    singleMean k (translated k v J j) = singleMean k J :=
  mean_perm (Equiv.subRight (adjust k (blank k) j v))
    (fun C ↦ expectation secrets (translated k v J j C))
    (fun C ↦ expectation secrets (J C)) (fun _ ↦ rfl)

theorem translated_power (v : Y) (J : Panel k) (j : Fin N) :
    powerOf k (translated k v J j) = powerOf k J := by
  unfold powerOf
  refine congrArg (fun x : ℝ ↦ x / Q) ?_
  exact mean_perm (Equiv.subRight (adjust k (blank k) j v)) _ _ (fun _ ↦ rfl)

theorem response_power (f : Guess k) (v : Y) :
    powerOf k (responseAt k f v) ≤ Q * freeRate k f v := by
  rw [powerOf,div_le_iff₀ (by positivity : 0 < Q),mul_right_comm,← sq,size_identity k |>.symm,
    freeRate,singleMean,← expectation_const_mul]
  apply Span.mono_E
  intro C
  rw [PiLp.norm_sq_eq_of_L2,SquaredBias.expectation_uniform_eq_sum_div,
    mul_div_cancel₀ _ (by positivity : Dcard ≠ 0)]
  apply Finset.sum_le_sum
  intro t _
  change ‖responseAt k f v C t‖^2 ≤ responseAt k f v C t
  rw [Real.norm_eq_abs,sq_abs]
  obtain ⟨h,g⟩ := response_range k f v C t
  nlinarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
