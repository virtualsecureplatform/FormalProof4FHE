import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenSpreadGame

/-! # Collision bounds for a fixed label independent of the disclosed rows -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

variable {I : Type} [DecidableEq I] (tag : Secret k → I)

noncomputable def taggedHit (t u : Secret k) (C : CType) :=
  if tag t = tag u then hit k 0 t C * hit k 0 u C else 0

noncomputable def taggedPairs (C : CType) :=
  ∑ t ∈ side k j true, ∑ u ∈ side k j true, taggedHit k tag t u C

theorem tagged_nonneg (t u : Secret k) (C : CType) : 0 ≤ taggedHit k tag t u C := by
  unfold taggedHit
  split
  · exact mul_nonneg (hit_nonneg k _ _ _) (hit_nonneg k _ _ _)
  exact le_rfl

theorem tagged_pairs_nonneg (C : CType) : 0 ≤ taggedPairs k j tag C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tagged_nonneg k tag _ _ _

theorem tagged_cross (hj : j ∉ T) (t u : Secret k) (ht : t j = true) (hu : u j = true) :
    hiddenMean k T (taggedHit k tag t u) ≤ hiddenMean k T (jointHit k T t u) +
      (if tag t = tag u then 1/Q^2 else 0) := by
  have hn : 0 ≤ hiddenMean k T (jointHit k T t u) :=
    (hidden_const k T 0).symm.le.trans (hidden_mono k T (joint_nonneg k T t u))
  by_cases he : tag t = tag u
  · rw [ite_eq_left he]
    by_cases ha : agreesOff k T t u
    · have hh : taggedHit k tag t u = jointHit k T t u := by
        funext C; simp only [taggedHit,jointHit,he,ha,ite_true]
      rw [hh]
      exact le_add_of_nonneg_right (by positivity)
    refine le_add_of_nonneg_of_le hn ?_
    apply (le_div_iff₀' (by positivity : 0 < Q^2)).mpr
    change Q^2 * hiddenMean k T (fun C ↦ taggedHit k tag t u C) ≤ _
    simp only [taggedHit,he,ite_true,sq,mul_assoc,anchored_pair k T j hj t u ht hu,
      outside_collision k T t u ha,le_refl]
  have hh : taggedHit k tag t u = fun _ ↦ 0 := by funext C; simp [taggedHit,he]
  rw [hh,hidden_const,ite_eq_right he,add_zero]
  exact hn

theorem tagged_mean (hj : j ∉ T) (m : ℕ)
    (hm : ∀ t, ((side k j true).filter fun u ↦ tag t = tag u).card ≤ m) :
    hiddenMean k T (taggedPairs k j tag) ≤ Q + (2:ℝ)^T.card * modulus k + m := by
  refine le_trans ?_ (add_le_add (match_mean k T j hj) le_rfl)
  have hs : ((side k j true).card:ℝ) ≤ Q^2 := by rw [sides_half]; linarith [sq_nonneg Q]
  have h : (∑ _t ∈ side k j true, (m:ℝ)*(1/Q^2)) ≤ (m:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity :
      0 ≤ (m:ℝ)*(1/Q^2))).trans_eq (by field_simp)
  refine le_trans ?_ (add_le_add le_rfl h)
  unfold taggedPairs matchCount
  rw [hidden_sum,hidden_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  rw [hidden_sum,hidden_sum]
  refine (Finset.sum_le_sum (s := side k j true) (fun u hu ↦ tagged_cross k T j tag hj t u
    (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm t)) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
