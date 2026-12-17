import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityTwo
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Uniform planted matrices with half of the secret disclosed -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (square_mean)
local notation "secrets" => ($ᵗ Secret k)
local notation "matrices" => ($ᵗ CType)
local notation "V" => Fin N → R
local notation "A0" => Matrix (Fin (size k - 1)) (Fin N) R
local notation "smallLWE" => binary (size k - 1) N (RecursiveQuadraticParameters.narrow k)
local notation "blanks" => ($ᵗ (Fin N → R))
local notation "signals" => batch (modulus k) (size k - 1) N W
local notation "InCol" => (A0 × (Fin N → R))
local notation "realCol" => LearningWithErrors.distr smallLWE
local notation "randCol" => LearningWithErrors.uniformDistr smallLWE
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

variable {I : Type} (tag : Secret k → I) (G : I → Test k)

noncomputable def uniformSquare :=
  expectation secrets fun t ↦ if t j then expectation matrices fun C ↦
    (bias (projectionBits k T t) (G (tag t) (plantRow k j t C)))^2 else 0

theorem uniform_transfer (B : Polynomial ℕ) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} ((pairBudget B).eval k) ∧
      ∀ (G : I → Test k), (∀ x, affordable k (G x) (B.eval k)) →
        uniformSquare k T j tag G ≤ averageBias k T j tag G + 2 * costL f := by
  obtain ⟨f,hf,h⟩ := square_close k B
  refine ⟨f,hf,fun G hg ↦ ?_⟩
  rw [uniformSquare,averageBias,plantedEvent,← expectation_const secrets (2 * costL f),
    ← expectation_add]
  apply Span.mono_E
  intro t
  have hu := h T j t (projectionBits k T t) (G (tag t)) (hg _)
  split
  · rw [abs_sub_comm] at hu
    refine (sub_le_iff_le_add.mp (abs_le.mp hu).2).trans ?_
    rw [add_comm (2 * costL f)]
    apply add_le_add _ le_rfl
    apply hidden_mono
    intro C
    rw [← sq_abs]
    rw [sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (bias_range _ _)
  exact le_add_of_nonneg_right ((abs_nonneg _).trans hu)

theorem uniform_square_secure {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (hl : Hard shorter) (B : Polynomial ℕ)
    (sets : ∀ i, Finset (Fin (dimension i))) (l : ∀ i, Fin (dimension i))
    (tags : ∀ i, Secret i → J i) (hj : ∀ i, l i ∉ sets i)
    (ha : ∀ i, admissible i (sets i) (l i) (tags i)) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (G : J i → Test i), (∀ x, affordable i (G x) (B.eval i)) →
        uniformSquare i (sets i) (l i) (tags i) G ≤ ε i := by
  obtain ⟨ε,hε,he⟩ := average_uniform sets l tags hj ha hl B
  choose f hf hu using fun i ↦ uniform_transfer i (sets i) (l i) (tags i) B
  refine ⟨_,negligible_ofReal_add hε (scaled 2 (hl (pairBudget B) f hf)),?_⟩
  intro i g hg
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact (hu i g hg).trans (add_le_add (he i g hg) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
