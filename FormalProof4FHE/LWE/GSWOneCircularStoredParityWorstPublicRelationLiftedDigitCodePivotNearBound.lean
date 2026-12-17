import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotNearCount

/-! # Removing partial recovery by alternative signals from the circular game -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

variable (T : Finset (Fin (dimension k))) (ht : T.card + depth k ≤ size k)

noncomputable def fewNear (f : Guess k) (v : Y) (j : Fin N) (r : ℕ) : KernelTrial k :=
  fun H E e C B ↦ if h : ∃! t, jointKernel k j C B t then
    if (r:ℝ) * nearCopies k T f v j H E e C (Classical.choose h) < Q then
      trueWin k f v j H E e C B else 0
    else 0

theorem near_nonneg (f : Guess k) (v : Y) (j : Fin N) (H : HType) (E : AType)
    (e : Body k) (C B : CType) : 0 ≤ nearAverage k T f v j H E e C B := by
  conv_lhs => rw [← expectation_const secrets (0:ℝ)]
  apply Span.mono_E
  intro u
  unfold nearScore
  split <;> norm_num

include ht in
theorem near_bounds (f : Guess k) (v : Y) (j : Fin N) (r : ℕ)
    (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    jointMean k (fewNear k T f v j r) ≤ kernelRate k f v j ∧
    kernelRate k f v j ≤ jointMean k (fewNear k T f v j r) +
      ((r:ℝ) * partialPeak k T j ((feedPoly+P).eval k) + (1/2:ℝ)^k) := by
  have ht' (H E e C B) : 0 ≤ trueWin k f v j H E e C B ∧ trueWin k f v j H E e C B ≤ 1 := by
    unfold trueWin
    split
    · dsimp only
      split <;> norm_num
    norm_num
  rw [true_law]
  constructor
  · apply joint_mono
    intro H E e C B
    unfold fewNear
    split_ifs <;> first | exact le_rfl | exact (ht' H E e C B).1
  let U : KernelTrial k := fun H E e C B ↦ (r:ℝ) * Q * nearAverage k T f v j H E e C B
  let V : KernelTrial k := fun _ _ _ C _ ↦ if ambiguous k T C then 1 else 0
  have hu : jointMean k U ≤ (r:ℝ) * partialPeak k T j ((feedPoly+P).eval k) := by
    have he : jointMean k U = (r:ℝ) * Q * jointMean k (nearAverage k T f v j) := by
      simp only [U,jointMean,average,expectation_const_mul]
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (near_average_bound k T f v j P hf) (by positivity)
  have hv : jointMean k V ≤ (1/2:ℝ)^k := by
    simp only [V,jointMean,average,expectation_const]
    exact ambiguous_tiny k T ht
  refine le_trans ?_ (add_le_add le_rfl (add_le_add hu hv))
  rw [← joint_add,← joint_add]
  apply joint_mono
  intro H E e C B
  have hn : 0 ≤ U H E e C B :=
    mul_nonneg (by positivity) (near_nonneg k T f v j H E e C B)
  have hm : 0 ≤ V H E e C B := by unfold V; split <;> norm_num
  simp only [Pi.add_apply,fewNear]
  split
  next h =>
    split
    · exact le_add_of_nonneg_right (add_nonneg hn hm)
    next he =>
      rw [zero_add]
      refine (ht' H E e C B).2.trans ?_
      by_cases hc : ambiguous k T C
      · exact le_add_of_nonneg_of_le hn (by simp [V,hc])
      apply le_add_of_le_of_nonneg _ hm
      unfold U
      rw [near_count k T f v j H E e C B hc h]
      field_simp
      exact le_of_not_gt he
  next h =>
    simp only [trueWin,dite_eq_right h,zero_add]
    exact add_nonneg hn hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
