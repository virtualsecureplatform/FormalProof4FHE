import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeIrregular

/-! # One fixed coordinate target suffices for the full recovery game -/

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

theorem pivot_le (i : Fin D) (J : (Y) → ℝ) (hn : ∀ v, 0 ≤ J v)
    (he : ∀ v, IsUnit (v i) → J (pivot i) = J v) :
    J (pivot i) ≤ expectation targets J + expectation targets J := by
  have hh := mean_perm (Equiv.addRight (pivot i : Y))
    (fun v ↦ J (v + pivot i)) J (fun _ ↦ rfl)
  conv_rhs => rhs; rw [← hh]
  rw [← expectation_add]
  conv_lhs => rw [← expectation_const targets (J (pivot i))]
  apply Span.mono_E
  intro v
  rcases adjacent (v i) (by unfold modulus; exact ⟨_,rfl⟩) with h|h
  · rw [he v h]
    exact le_add_of_nonneg_right (hn _)
  have ht : IsUnit ((v + pivot i : Y) i) := by simpa [pivot] using h
  rw [he _ ht]
  exact le_add_of_nonneg_left (hn _)

theorem natural_nonneg (f : Guess k) (y : Y) : 0 ≤ naturalRate k f y := by
  refine mul_nonneg (by positivity : 0 ≤ Q) ?_
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  apply Span.mono_E
  intro C
  conv_lhs => rw [← expectation_const secrets (0:ℝ)]
  apply Span.mono_E
  intro t
  split
  · exact (response_range k f y C t).1
  exact le_rfl

theorem free_nonneg (f : Guess k) (y : Y) : 0 ≤ freeRate k f y := by
  conv_lhs => rw [← expectation_const matrices (0:ℝ)]
  apply Span.mono_E
  intro C
  conv_lhs => rw [← expectation_const secrets (0:ℝ)]
  exact Span.mono_E _ fun t ↦ (response_range k f y C t).1

theorem mass_identity (J : (Y) → ℝ) :
    (expectation targets fun y ↦ Q * expectation matrices fun C ↦
      expectation secrets fun t ↦ if imageOf k C t = y then J y else 0) =
    expectation matrices fun C ↦ expectation secrets fun t ↦ J (imageOf k C t) := by
  simp only [← expectation_const_mul]
  rw [swap targets matrices]
  apply congrArg (expectation _)
  funext C
  rw [swap targets secrets]
  apply congrArg (expectation _)
  funext t
  rw [expectation_const_mul,SquaredBias.expectation_uniform_eq_sum_div,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),mul_div_cancel₀ _ (by positivity : Q ≠ 0)]

theorem score_le_pivot (f : Guess k) (i : Fin D) :
    Affine.Lossy.score k f ≤ naturalRate k f (pivot i) +
      ((targetLoss k + targetLoss k) + expectation targets (exceptional k)) := by
  refine le_trans ?_ (add_le_add le_rfl (rare_actual k))
  rw [← natural_average,← mass_identity]
  conv_rhs => lhs; rw [← expectation_const targets (naturalRate k f (pivot i))]
  rw [← expectation_add]
  apply Span.mono_E
  intro y
  by_cases h : regular k y
  · obtain ⟨j,hj⟩ := h
    rw [(same_rates k f i j y hj).1]
    have hr : regular k y := ⟨j,hj⟩
    simp [exceptional,hr,expectation_const]
  refine le_add_of_nonneg_of_le (natural_nonneg k f _) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro t
  simp only [exceptional,ite_eq_left h]
  split
  · exact (response_range k f y C t).2
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
