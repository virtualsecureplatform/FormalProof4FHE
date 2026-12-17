import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParitySubstitute
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # The uncovered part of full recovery after parity substitutions -/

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

open Correction.Affine.Rigidity.Public (swap)

abbrev Replacement (i : ℕ) (I : Type) :=
  Matrix (Fin (size i)) (Fin (count i)) (ZMod (modulus i)) →
  Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i)) → Body i →
    I → Secret i → Secret i

noncomputable def experiment (F : HType → AType → Body k → Secret k → CType → ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    expectation secrets fun t ↦ if t j then
      expectation matrices fun C ↦ F H E e t (plantRow k j t C) else 0

theorem experiment_mono {F G : HType → AType → Body k → Secret k → CType → ℝ}
    (h : ∀ H E e t C, F H E e t C ≤ G H E e t C) :
    experiment k j F ≤ experiment k j G := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply Span.mono_E
  intro t
  split
  · exact Span.mono_E _ fun _ ↦ h _ _ _ _ _
  exact le_rfl

theorem experiment_linear (F G : HType → AType → Body k → Secret k → CType → ℝ) (a : ℝ) :
    experiment k j (fun H E e t C ↦ F H E e t C + a * G H E e t C) =
      experiment k j F + a * experiment k j G := by
  unfold experiment
  simp only [← expectation_const_mul,← expectation_add]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext t
  split <;> simp [expectation_add,expectation_const_mul]

variable (p : Plan k) (g : MatrixReader k)

noncomputable def correct (H : HType) (E : AType) (e : Body k) (t : U) (C : CType) : ℝ :=
  if g (matrixInput k p j C t H E e) = t then 1 else 0

theorem actual_load : kernelLoad k p j g = experiment k j (correct k j p g) := by
  rw [load_planted,plantedRate,experiment]
  let J := fun (t : U) C H E e ↦ if t j then
    correct k j p g H E e t (plantRow k j t C) else 0
  have he (t : U) :
      (if t j then expectation matrices (fun C ↦ trialValue k p j g (plantRow k j t C) t)
        else 0) = expectation matrices (fun C ↦ expectation ($ᵗ HType) fun H ↦
          expectation Z fun E ↦ expectation err fun e ↦ J t C H E e) := by
    split
    next ht => simp only [J,ht,ite_true,trialValue,correct]
    next ht => simp only [J,ht,Bool.false_eq_true,ite_false,expectation_const]
  simp_rw [he,swap matrices ($ᵗ HType),swap matrices Z,swap matrices err,
    swap secrets ($ᵗ HType),swap secrets Z,swap secrets err]
  apply congrArg (expectation _)
  funext H
  apply congrArg (expectation _)
  funext E
  apply congrArg (expectation _)
  funext e
  apply congrArg (expectation _)
  funext t
  split
  next ht => simp only [J,ht,ite_true]
  next ht => simp only [J,ht,Bool.false_eq_true,ite_false,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
