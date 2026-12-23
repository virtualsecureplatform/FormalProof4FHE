import FormalProof4FHE.LWE.GSWOneCircularTangentScale

/-! # A squared conditional bias from two independent samples sharing one secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
open Restriction Recycle BinaryGuessCheck Extrapolate GSWQuadraticPreimage Prediction GSWSelfKey

section Pair
variable {α : Type} (U : ProbComp α) (T : α → ProbComp Bool)

def compare (x y : α) :=
  signedChoice (square (pure x) U T y) (U >>= square (pure x) U T)

theorem drop (S : ProbComp α) (A B : ProbComp Bool) :
    evalDist (signedChoice A (S >>= fun _ ↦ B)) = evalDist (signedChoice A B) := by
  unfold signedChoice
  refine evalDist_bind_congr' _ fun b ↦ ?_
  cases b
  · exact evalDist_map_eq_of_evalDist_eq
      (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero S (by simp) B) _
  rfl

theorem average_square (S P : ProbComp α) :
    evalDist (S >>= fun x ↦ P >>= square (pure x) U T) =
      evalDist (P >>= square S U T) := by
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun y ↦ ?_
  simp only [square, signed, Nat.zero_mod, ite_true, pure_bind]
  rw [evalDist_bind_signedChoice]
  rw [drop]
  simp [gate, bind_assoc]

theorem compare_score (S : ProbComp α) :
    (Pr[= true | S >>= fun x ↦ S >>= compare U T x]).toReal =
      1/2 + (delta S U T)^2 / 4 := by
  have h : evalDist (S >>= fun x ↦ S >>= compare U T x) =
      evalDist (signedChoice (S >>= square S U T) (U >>= square S U T)) := by
    have hx (x : α) : evalDist (S >>= compare U T x) =
        evalDist (signedChoice (S >>= square (pure x) U T) (U >>= square (pure x) U T)) := by
      unfold compare
      rw [evalDist_bind_signedChoice]
      exact drop S _ _
    refine (evalDist_bind_congr' S hx).trans ?_
    rw [evalDist_bind_signedChoice]
    unfold signedChoice
    refine evalDist_bind_congr' _ fun b ↦ ?_
    cases b
    · exact evalDist_map_eq_of_evalDist_eq (average_square U T S U) _
    exact average_square U T S S
  rw [probOutput_congr rfl h, probOutput_true_signedChoice]
  have he := square_delta S U T
  unfold delta score at he ⊢
  linarith

end Pair

variable {q d n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" => BatchTranscript (ZMod q) d n
local notation "Input" => BatchTranscript (ZMod q) d (n+n)

def fixed (n : ℕ) (s : Bits d) : ProbComp (BatchTranscript (ZMod q) d n) := do
  let A ← $ᵗ Masks q d n
  let f ← ProbComp.sampleIID n χ
  return (A, vecMul (binaryEmbed s) A + f)

variable (K : BatchTranscript (ZMod q) d n → BatchTranscript (ZMod q) d n → ProbComp Bool)

def run (X : Input) := Function.uncurry K (splitEquiv (ZMod q) d n n X)

theorem real :
    evalDist (LearningWithErrors.realExperiment (binary d (n+n) χ) (run K)) =
      evalDist (do
        let s ← $ᵗ Bits d
        let x ← fixed χ n s
        let y ← fixed χ n s
        K x y) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist d n n ($ᵗ (Bits d)) binaryEmbed χ)
    (fun x ↦ Function.uncurry K (TwoBlock.toTranscriptPair x))
  simp only [bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    bind_assoc, pure_bind, fixed]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem uniform :
    evalDist (LearningWithErrors.randomExperiment (binary d (n+n) χ) (run K)) =
      evalDist (do
        let x ← $ᵗ Raw
        let y ← $ᵗ Raw
        K x y) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d (n+n) χ) = ($ᵗ Input) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  let E := splitEquiv (ZMod q) d n n
  exact (evalDist_bind_bijective_uniform_cross E E.bijective (Function.uncurry K)).trans
    (Restriction.split_draw (Equiv.refl (Raw × Raw)) (Function.uncurry K)).symm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
