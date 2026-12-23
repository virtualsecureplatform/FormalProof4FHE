import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePanelMatrix

/-! # Bounding fresh recovery on a fixed output bit -/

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

local notation "pads" => ($ᵗ Body k)

theorem pin_single (p : Plan k) (j : Fin N) (f : Guess k) (hf : Pinned k j f) :
    singleMean k (shiftPanel k p f).val = anchoredMean k j (shiftPanel k p f) := by
  rw [single_sum,anchoredMean]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hn (v) : f v ≠ t := fun he ↦ ht
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrFun he j).symm.trans (hf v)⟩)
  change (expectation matrices fun C ↦ shiftedScore k p f C t) = 0
  simp only [shiftedScore,hn,ite_false,expectation_const]

theorem pin_dominates (p : Plan k) (j : Fin N) (f : Guess k) :
    shiftedKernel k p f j ≤ singleMean k (shiftPanel k p (pinned k j f)).val := by
  rw [shifted_kernel_eq,pin_single k p j _ (pin_ok k j f)]
  refine (unique_comparison k j _).1.trans ?_
  unfold anchoredMean
  apply div_le_div_of_nonneg_right _ (sq_nonneg Q)
  apply Finset.sum_le_sum
  intro t ht
  have he : t j = true := (Finset.mem_filter.mp ht).2
  apply Span.mono_E
  intro C
  change shiftedScore k p f C t ≤ shiftedScore k p (pinned k j f) C t
  unfold shiftedScore
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  split
  next h =>
    have hh : pinned k j f (shiftedInput k p H E e C (imageOf k C t) t) = t := by
      funext i
      by_cases hi : i = j <;> simp [pinned,h,hi,he]
    rw [ite_eq_left hh]
  split <;> norm_num

theorem matrix_largest (p : Plan k) (j : Fin N) (f : Guess k) :
    ∃ z : Body k, matrixKernel k p f j ≤ shiftedKernel k p (moved k j f z) j := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ shiftedKernel k p (moved k j f z) j) Finset.univ_nonempty
  refine ⟨z,?_⟩
  rw [← matrix_kernel_law]
  conv_rhs => rw [← expectation_const pads (shiftedKernel k p (moved k j f z) j)]
  exact Span.mono_E _ fun a ↦ hz a (Finset.mem_univ _)

theorem matrix_smallest (p : Plan k) (j : Fin N) (f : Guess k) :
    ∃ z : Body k, shiftedKernel k p (moved k j f z) j ≤ matrixKernel k p f j := by
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ
    (fun z ↦ shiftedKernel k p (moved k j f z) j) Finset.univ_nonempty
  refine ⟨z,?_⟩
  rw [← matrix_kernel_law]
  conv_lhs => rw [← expectation_const pads (shiftedKernel k p (moved k j f z) j)]
  exact Span.mono_E _ fun a ↦ hz a (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
