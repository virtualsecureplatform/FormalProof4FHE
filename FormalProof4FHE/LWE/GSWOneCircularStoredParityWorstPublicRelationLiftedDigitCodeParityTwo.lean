import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityCritical
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Transferring squared parity bias with two fixed queries -/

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
local notation "srcCol" => batch (modulus k) (size k - 1) N W
local notation "InCol" => (A0 × (Fin N → R))
local notation "realCol" => LearningWithErrors.distr smallLWE
local notation "randCol" => LearningWithErrors.uniformDistr smallLWE
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

def agreeTwice (a b u v : Bool) := decide ((a = u) ↔ (b = v))

theorem two_signs (a b u v : Bool) :
    agreesSign a u * agreesSign b v =
      2 * (if agreeTwice a b u v then (1:ℝ) else 0) - 1 := by
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num [agreesSign,agreeTwice]

theorem two_queries (y : U) (f : Secret k → Bool) :
    (bias y f)^2 = expectation secrets fun a ↦ expectation secrets fun b ↦
      2 * (if agreeTwice (dotBit y a) (dotBit y b) (f a) (f b) then (1:ℝ) else 0) - 1 := by
  simp only [← two_signs,expectation_const_mul,← Finset.expect_mul,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,bias,sq]

noncomputable def pairBudget (B : Polynomial ℕ) :=
  (plantPoly+B) + (plantPoly+B) + 1

theorem pair_build (t y a b : U) (r : V) (g : Test k)
    (B : Polynomial ℕ) (hg : affordable k g (B.eval k)) :
    Builds srcCol {(fun x ↦ agreeTwice (dotBit y a) (dotBit y b)
      (g (plantRow k j t (withheld k T r x)) a)
      (g (plantRow k j t (withheld k T r x)) b))} ((pairBudget B).eval k) := by
  let A := plantRow k j t ∘ withheld k T r
  have hw : Builds srcCol (pull A (codeWires k)) (plantPoly.eval k) := by
    have h := (plant_bundle k j t).subst (withheld k T r)
    have hu := (withheld_gates k T r).series h
    unfold pull at hu
    rw [Set.image_image,zero_add] at hu
    exact hu
  have hf (i : U) : Builds srcCol {fun x ↦ g (A x) i} (plantPoly.eval k + B.eval k) := by
    have h := (hg i).subst A
    unfold pull at h
    rw [Set.image_singleton] at h
    exact hw.series h
  simp only [pairBudget,Polynomial.eval_add,Polynomial.eval_one]
  exact combine (hf a) (hf b) (agreeTwice (dotBit y a) (dotBit y b))

theorem square_close (B : Polynomial ℕ) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} ((pairBudget B).eval k) ∧
      ∀ (T : Finset (Fin N)) (j : Fin N) (t y : U) (g : Test k), affordable k g (B.eval k) →
        |hiddenMean k T (fun C ↦ (bias y (g (plantRow k j t C)))^2) -
          expectation matrices (fun C ↦ (bias y (g (plantRow k j t C)))^2)| ≤ 2 * costL f := by
  obtain ⟨f,hf,h⟩ := col_max k ((pairBudget B).eval k)
  refine ⟨f,hf,?_⟩
  intro T j t y g hg
  rw [← withheld_uniform k T (fun C ↦ (bias y (g (plantRow k j t C)))^2),hiddenMean]
  apply avg_close
  intro r
  simp_rw [two_queries]
  apply col_average
  intro a
  apply col_average
  intro b
  have he := h _ (pair_build k T j t y a b r g B hg)
  simp only [SquaredBias.expectation_sub,expectation_const_mul,expectation_const,
    sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
