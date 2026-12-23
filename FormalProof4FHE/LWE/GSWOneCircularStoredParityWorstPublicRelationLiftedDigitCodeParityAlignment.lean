import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityExperiment
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Bounding successful answers with predictable projected parities -/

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

variable {I : Type} (tag : Secret k → I) (p : Plan k) (g : MatrixReader k)
  (u : Replacement k I)

noncomputable def alignment (H : HType) (E : AType) (e : Body k) (t : U) (C : CType) :=
  (bias (projectionBits k T t) (substitute k T j p g H E e (u H E e (tag t)) C))^2

noncomputable def lowAlignment (a : ℕ) :=
  experiment k j fun H E e t C ↦
    if (a:ℝ) * alignment k T j tag p g u H E e t C < 1 then
      correct k j p g H E e t C else 0

theorem aligned_bound (B : Polynomial ℕ) (hg : Reads k g (B.eval k)) {ε : ℝ}
    (he : ∀ F : I → Test k, (∀ x, affordable k (F x) ((parityCost B).eval k)) →
      uniformSquare k T j tag F ≤ ε) :
    experiment k j (alignment k T j tag p g u) ≤ ε := by
  rw [experiment,← expectation_const ($ᵗ HType) ε]
  apply Span.mono_E
  intro H
  rw [← expectation_const Z ε]
  apply Span.mono_E
  intro E
  rw [← expectation_const err ε]
  apply Span.mono_E
  intro e
  exact he (fun x ↦ substitute k T j p g H E e (u H E e x))
    (fun x ↦ substitute_cost k T j p g H E e _ B hg)

theorem alignment_sandwich (a : ℕ) :
    lowAlignment k T j tag p g u a ≤ kernelLoad k p j g ∧
    kernelLoad k p j g ≤ lowAlignment k T j tag p g u a +
      (a:ℝ) * experiment k j (alignment k T j tag p g u) := by
  rw [actual_load,lowAlignment,← experiment_linear]
  constructor
  · apply experiment_mono
    intro H E e t C
    split
    · exact le_rfl
    unfold correct
    split <;> norm_num
  apply experiment_mono
  intro H E e t C
  split
  · apply le_add_of_nonneg_right
    unfold alignment
    positivity
  next h =>
    rw [zero_add]
    refine le_trans ?_ (le_of_not_gt h)
    unfold correct
    split <;> norm_num

theorem alignment_secure {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (hl : Hard shorter) (B : Polynomial ℕ)
    (sets : ∀ i, Finset (Fin (dimension i))) (l : ∀ i, Fin (dimension i))
    (tags : ∀ i, Secret i → J i) (hj : ∀ i, l i ∉ sets i)
    (ha : ∀ i, admissible i (sets i) (l i) (tags i))
    (plan : ∀ i, Plan i) (G : ∀ i, MatrixReader i) (hg : ∀ i, Reads i (G i) (B.eval i))
    (U' : ∀ i, Replacement i (J i)) :
    negligible (fun i ↦ ENNReal.ofReal (experiment i (l i)
      (alignment i (sets i) (l i) (tags i) (plan i) (G i) (U' i)))) := by
  obtain ⟨ε,hε,he⟩ := uniform_square_secure hl (parityCost B) sets l tags hj ha
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (aligned_bound i _ _ _ _ _ _ B (hg i) (he i))) hε

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
