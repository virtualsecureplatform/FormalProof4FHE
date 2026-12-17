import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityPartial
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # A second moment bound within each disclosed class -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open Disclosure.Selective
open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "AType" => Matrix (Fin N) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

def balanced (S : Finset (Secret k)) :=
  S ⊆ side k j true ∧ (S.card:ℝ) ≤ Q ∧
    ∀ t ∈ S, ((S.filter (agreesOff k T t)).card:ℝ) * modulus k ≤ Q

noncomputable def weight (S : Finset (Secret k)) (C : CType) :=
  ∑ t ∈ S, ModularCode.hit k 0 t C

theorem weight_nonneg (S : Finset (Secret k)) (C : CType) :
    0 ≤ weight k S C := Finset.sum_nonneg fun _ _ ↦ hit_nonneg k _ _ _

theorem class_variance (hj : j ∉ T) (S : Finset (Secret k)) (hs : balanced k T j S) :
    hiddenMean k T (fun C ↦ (∑ t ∈ S, centeredHit k 0 t C)^2) ≤ 2 * Q^2 := by
  rw [hidden_square k T S (centeredHit k 0)]
  have he (t : Secret k) (ht : t ∈ S) :
      (∑ u ∈ S, hiddenMean k T (fun C ↦ centeredHit k 0 t C * centeredHit k 0 u C)) ≤ Q + Q := by
    refine (Finset.sum_le_sum (fun u hu ↦ hidden_cov_le k T j hj t u
      (Finset.mem_filter.mp (hs.1 ht)).2 (Finset.mem_filter.mp (hs.1 hu)).2)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left ht,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (hs.2.2 t ht)
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs.2.1 (by positivity : 0 ≤ Q+Q)).trans_eq (by ring)

theorem class_square (hj : j ∉ T) (S : Finset (Secret k)) (hs : balanced k T j S) :
    hiddenMean k T (fun C ↦ (weight k S C)^2) ≤ 6 := by
  have hq : 0 < Q := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  rw [← hidden_factor]
  have he (C : CType) : Q^2 * weight k S C ^ 2 ≤
      2 * (∑ t ∈ S, centeredHit k 0 t C)^2 + 2 * Q^2 := by
    simp only [centeredHit,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    unfold weight
    have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2.1 2
    nlinarith only [hc,sq_nonneg (Q * (∑ t ∈ S, ModularCode.hit k 0 t C) - 2 * S.card)]
  refine (hidden_mono k T he).trans ?_
  rw [hidden_add,hidden_factor,hidden_const]
  linarith only [class_variance k T j hj S hs]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
