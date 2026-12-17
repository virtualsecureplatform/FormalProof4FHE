import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityPlanted
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # A uniform bound for predicting the parity of a planted projection -/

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

open Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample (precision)

variable {I : Type} (tag : Secret k → I) (G : I → Test k)

def inverted (g : Test k) : Test k := fun C x ↦ !(g C x)

noncomputable def averageBias :=
  plantedEvent k T j fun t C ↦ |bias (projectionBits k T t) (G (tag t) C)|

theorem bias_range (y : Prediction.Bits n) (g : Prediction.Bits n → Bool) :
    |bias y g| ≤ 1 := by
  unfold bias
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← Finset.expect_const (Finset.univ_nonempty (α := Prediction.Bits n)) (-1:ℝ)]
    exact Finset.expect_le_expect fun _ _ ↦ by unfold agreesSign; split <;> norm_num
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ by unfold agreesSign; split <;> norm_num

theorem bias_threshold (d : ℕ) (hk : 2 ≤ k) (y : Prediction.Bits n)
    (g : Prediction.Bits n → Bool) :
    |bias y g| ≤ (if 1 ≤ (k:ℝ)^(2*(d+1)) * bias y g then 1 else 0) +
      (if 1 ≤ (k:ℝ)^(2*(d+1)) * bias y (fun x ↦ !(g x)) then 1 else 0) + precision d k := by
  rw [opposite]
  have hp : 0 ≤ precision d k := by unfold precision; positivity
  have hu := bias_range y g
  split
  · split <;> linarith
  next ha =>
    split
    · linarith
    next hb =>
      rw [zero_add,zero_add,precision,le_div_iff₀ (by positivity),mul_comm]
      have hs : ((k:ℝ) + 1)^(d+1) ≤ (k:ℝ)^(2*(d+1)) := by
        rw [pow_mul]
        have h : 2 ≤ (k:ℝ) := by exact_mod_cast hk
        gcongr
        nlinarith
      refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
      rcases le_total 0 (bias y g) with h|h
      · rw [abs_of_nonneg h]; exact le_of_not_ge ha
      rw [abs_of_nonpos h]; exact le_of_not_ge hb

theorem average_bound (d : ℕ) (hk : 2 ≤ k) :
    averageBias k T j tag G ≤ projectedRate k T j tag (2*(d+1)) G +
      projectedRate k T j tag (2*(d+1)) (inverted k ∘ G) + precision d k := by
  unfold averageBias projectedRate plantedEvent
  conv_rhs => rw [← expectation_add,← expectation_const ($ᵗ Secret k) (precision d k),← expectation_add]
  apply Span.mono_E
  intro t
  split
  · rw [← hidden_add,← hidden_const k T (precision d k),← hidden_add]
    exact hidden_mono k T fun C ↦ bias_threshold k d hk (projectionBits k T t)
      (G (tag t) (plantRow k j t C))
  simp only [zero_add]
  unfold precision
  positivity

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
