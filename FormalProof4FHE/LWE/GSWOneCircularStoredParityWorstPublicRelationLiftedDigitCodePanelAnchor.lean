import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelRow

/-! # Average payoff for an anchored uniform kernel vector -/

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


noncomputable def anchoredMean (j : Fin N) (J : BoundedPanel k) :=
  (∑ t ∈ side k j true, expectation matrices (fun C ↦ J.val C t)) / Q^2

noncomputable def uniqueMean (j : Fin N) (J : BoundedPanel k) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if h : ∃! t, jointKernel k j C B t then
      (rowPanel k j J).val C (Classical.choose h) else 0

theorem anchored_law (j : Fin N) (J : BoundedPanel k) (v : Y) :
    panel_halfRate k (rowPanel k j J) v (side k j true) = anchoredMean k j J := by
  unfold panel_halfRate panel_loadAt anchoredMean
  rw [expectation_const_mul,matrix_sum k _ (fun t C ↦ panel_weight k (rowPanel k j J) v C t),
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← row_mean k j J t (Finset.mem_filter.mp ht).2 v]
  field_simp

theorem unique_law (j : Fin N) (J : BoundedPanel k) (v : Y) :
    uniqueMean k j J = panel_isolatedRate k (rowPanel k j J) v (side k j true) := by
  rw [panel_isolated_law]
  let e := Equiv.subRight (adjust k (blank k) j v)
  apply mean_perm e
  intro C
  apply mean_perm e
  intro B
  change _ = panel_uniqueTest k (rowPanel k j J) v (side k j true)
    (restoreRow k v j C) (restoreRow k v j B)
  unfold panel_uniqueTest
  rw [restore_joint]
  split
  · exact (row_invariant k j J C v _).symm
  rfl

theorem unique_comparison (j : Fin N) (J : BoundedPanel k) :
    uniqueMean k j J ≤ anchoredMean k j J ∧
    anchoredMean k j J ≤ 4 * uniqueMean k j J + 4 / Q := by
  let i : Fin D := ⟨0,by unfold size scale; positivity⟩
  rw [unique_law k j J (pivot i),← anchored_law k j J (pivot i)]
  exact panel_half_bounds k _ _ (pivot_nonzero k i) _ (sides_half k j true)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
