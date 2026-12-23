import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityHalf
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Transferring class bounds to the actual planted secret -/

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

variable {I : Type} [Fintype I] [DecidableEq I]
variable (tag : Secret k → I) (p : ℕ) (G : I → Test k)

theorem exposed_eq (C : CType) :
    exposed k T j tag p G C = (1/Q) * ∑ t ∈ side k j true,
      if imageOf k C t = 0 then
        if partialHeavy k T j p (G (tag t)) C then (1:ℝ) else 0
      else 0 := by
  have he (x : I) : chargeClass k T j (fiber k j tag x) p (G x) C =
      ∑ t ∈ side k j true, if tag t = x then
        (if imageOf k C t = 0 then
          if partialHeavy k T j p (G x) C then (1:ℝ) else 0
        else 0) else 0 := by
    rw [← Finset.sum_filter]
    unfold chargeClass
    split
    · simp only [weight,fiber,ModularCode.hit]
    · simp
  unfold exposed
  simp_rw [he]
  rw [Finset.sum_comm,div_eq_inv_mul,one_div]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

noncomputable def plantedEvent (F : Secret k → CType → ℝ) :=
  expectation ($ᵗ Secret k) fun t ↦ if t j then
    hiddenMean k T (fun C ↦ F t (plantRow k j t C)) else 0

theorem planted_identity (hj : j ∉ T) (F : Secret k → CType → ℝ) :
    plantedEvent k T j F = hiddenMean k T (fun C ↦ (1/Q) * ∑ t ∈ side k j true,
      if imageOf k C t = 0 then F t C else 0) := by
  let J := fun (t : U) (C : CType) ↦ if imageOf k C t = 0 then F t C else 0
  rw [plantedEvent,hidden_factor,hidden_sum k T _ J,SquaredBias.expectation_uniform_eq_sum_div,
    ← Finset.sum_filter,size_identity k]
  unfold side
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hidden_plant_mean k T j hj t (Finset.mem_filter.mp ht).2 (F t)]
  change Q * hiddenMean k T (J t) / Q^2 = (1/Q) * hiddenMean k T (J t)
  have hq : 0 < Q := by positivity
  field_simp

noncomputable def projectedRate :=
  plantedEvent k T j fun t C ↦
    if 1 ≤ (k:ℝ)^p * bias (projectionBits k T t) (G (tag t) C) then (1:ℝ) else 0

theorem projected_le (hj : j ∉ T) :
    projectedRate k T j tag p G ≤ hiddenMean k T (exposed k T j tag p G) := by
  rw [projectedRate,planted_identity k T j hj]
  apply hidden_mono
  intro C
  rw [exposed_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro t ht
  split
  next hz =>
    split
    next hb =>
      have hc : completable k T j C (projectionBits k T t) := by
        refine ⟨t,(Finset.mem_filter.mp ht).2,hz,fun i hi ↦ ?_⟩
        simp [projectionBits,hi]
      exact le_of_eq (ite_eq_left (show partialHeavy k T j p (G (tag t)) C from
        ⟨_,hc,hb⟩)).symm
    split <;> norm_num
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
