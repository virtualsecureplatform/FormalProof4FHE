import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixNear

/-! # Advantage of the approximate syndrome test -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords rows index)
open TFHE.NoiseBounds LatticeCrypto
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

namespace Approx
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag countCols order reorder MatrixIn Row problem close half)

variable (k : ℕ) (T : Columns k → Solution k)

noncomputable def bit (x : MatrixIn k × Row k) :=
  let u := T (reorder k x.1)
  decide (near k (reorder k x.1) u ∧ mag (x.2 ⬝ᵥ (u ∘ order k)) ≤ threshold k)

noncomputable def test (x : MatrixIn k × Row k) : ProbComp Bool := pure (bit k T x)

noncomputable def rate :=
  expectation ($ᵗ Columns k) fun W ↦ if near k W (T W) then (1:ℝ) else 0

theorem rate_eq : rate k T = expectation ($ᵗ MatrixIn k) fun A ↦
    if near k (reorder k A) (T (reorder k A)) then (1:ℝ) else 0 := by
  unfold rate
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    Fintype.card_congr (reorder k)]
  congr 1
  exact (Fintype.sum_equiv (reorder k) _ _ (fun _ ↦ rfl)).symm

theorem accepts (A : MatrixIn k) (b : Row k) :
    Pr[= true | test k T (A,b)].toReal =
      (if near k (reorder k A) (T (reorder k A)) then (1:ℝ) else 0) *
        close (threshold k) (T (reorder k A) ∘ order k) b := by
  by_cases h : near k (reorder k A) (T (reorder k A)) <;>
    by_cases g : mag (b ⬝ᵥ (T (reorder k A) ∘ order k)) ≤ threshold k <;>
      simp [test,bit,close,probOutput_pure,h,g]

theorem real :
    Pr[= true | LearningWithErrors.realExperiment (problem k) (test k T)].toReal =
      rate k T := by
  rw [rate_eq]
  simp only [LearningWithErrors.realExperiment,problem,LearningWithErrors.distr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext A
  let u := T (reorder k A)
  let p := if near k (reorder k A) u then (1:ℝ) else 0
  change _ = p
  rw [PartialSearch.event,← expectation_const ($ᵗ (Fin (depth k) → Bool)) p]
  apply congrArg (expectation _)
  funext s
  rw [PartialSearch.event,← expectation_const (ProbComp.sampleIID (countCols k) (RecursiveQuadraticParameters.narrow k)) p]
  apply expectation_congr_on_support
  intro e he
  rw [accepts]
  by_cases hu : near k (reorder k A) (T (reorder k A))
  · have hb := cancel k A u hu s e (fun j ↦ narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j))
    unfold u at hb
    simp only [p,u,close,hu,hb,ite_true,mul_one]
  simp [p,u,hu]

theorem blind (hk : 8 * (threshold k) < modulus k) :
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (test k T)].toReal ≤
      (1/2:ℝ) * rate k T := by
  rw [rate_eq,← expectation_const_mul]
  simp only [LearningWithErrors.randomExperiment,problem,LearningWithErrors.uniformDistr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  simp_rw [accepts]
  rw [expectation_const_mul]
  let u := T (reorder k A)
  by_cases hu : near k (reorder k A) (T (reorder k A))
  · have hn : u ∘ order k ≠ 0 := by
      intro h
      apply hu.1
      funext j
      obtain ⟨i,rfl⟩ := (order k).surjective j
      exact congrFun h i
    rw [ite_eq_left hu,one_mul,mul_one]
    exact half _ hn _ hk
  simp [hu]

theorem finite (hk : 8 * (threshold k) < modulus k) :
    rate k T ≤ 2 * LearningWithErrors.realAdvantage (problem k) (test k T) := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,real]
  have hb := blind k T hk
  linarith [le_abs_self (rate k T -
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (test k T)].toReal)]

end Approx

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
