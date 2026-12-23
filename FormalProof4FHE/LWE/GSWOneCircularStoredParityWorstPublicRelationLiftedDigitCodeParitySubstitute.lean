import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityUniform
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Parity queries after substituting candidate secrets in the decoder -/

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

open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem parity_gates {X : Type} {S : Signals X} (f : X → Prediction.Bits n)
    (x : Prediction.Bits n) {b : ℕ} (hf : ∀ i, Builds S {fun y ↦ f y i} b)
    (A : Finset (Fin n)) :
    Builds S {fun y ↦ decide ((∏ i ∈ A, bitSign (f y i && x i)) = -1)}
      (A.card * (b+2)) := by
  induction A using Finset.induction_on with
  | empty =>
    simp
    exact Builds.constant _ _
  | @insert i A hi ih =>
    let P := fun y ↦ ∏ j ∈ A, bitSign (f y j && x j)
    have hp (y : X) : P y = 1 ∨ P y = -1 := by
      apply sq_eq_one_iff.mp
      unfold P
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one (fun _ _ ↦ by unfold bitSign; split <;> norm_num)
    have he (y : X) : decide ((∏ j ∈ insert i A, bitSign (f y j && x j)) = -1) =
        xor (decide (P y = -1)) (f y i && x i) := by
      rw [Finset.prod_insert hi]
      change decide (bitSign (f y i && x i) * P y = -1) = _
      rcases hp y with h|h <;> cases hc : (f y i && x i) <;> norm_num [bitSign,h]
    simp only [he,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact (combine ih (hf i) (fun u v ↦ xor u (v && x i))).budget (by omega)

theorem dot_gates {X : Type} {S : Signals X} (f : X → Prediction.Bits n)
    (x : Prediction.Bits n) {b : ℕ} (hf : ∀ i, Builds S {fun y ↦ f y i} b) :
    Builds S {fun y ↦ dotBit (f y) x} (n * (b+2)) := by
  have h := parity_gates f x hf Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact h

noncomputable def parityCost (B : Polynomial ℕ) :=
  Tangent.Clique.Direct.Flip.Original.size * (feedPoly+B+2)

noncomputable def substitute (p : Plan k) (g : MatrixReader k)
    (H : HType) (E : AType) (e : Body k) (u : Secret k → Secret k) : Test k :=
  fun C x ↦ dotBit (projectionBits k T (g (matrixInput k p j C (u x) H E e))) x

theorem substitute_cost (p : Plan k) (g : MatrixReader k)
    (H : HType) (E : AType) (e : Body k) (u : Secret k → Secret k)
    (B : Polynomial ℕ) (hg : Reads k g (B.eval k)) :
    affordable k (substitute k T j p g H E e u) ((parityCost B).eval k) := by
  intro x
  simp only [parityCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq]
  refine dot_gates (fun C ↦ projectionBits k T (g (matrixInput k p j C (u x) H E e))) x ?_
  intro i
  by_cases hi : i ∈ T
  · simp only [projectionBits,hi,ite_true]
    exact (Builds.constant _ false).budget (Nat.zero_le _)
  simp only [projectionBits,hi,ite_false]
  rw [← Polynomial.eval_add]
  exact trial_finder k p j (u x) g H E e B hg i

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
