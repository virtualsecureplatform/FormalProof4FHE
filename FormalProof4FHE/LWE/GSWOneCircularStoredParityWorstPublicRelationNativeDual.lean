import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeCheck
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstDualHardness

/-! # A dual test for SIS with all public rows at the native dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag close half)

def countCols (k : ℕ) := Fintype.card (System.Coord k)
noncomputable def order (k : ℕ) : Fin (countCols k) ≃ System.Coord k := (Fintype.equivFin _).symm

abbrev MatrixIn (k : ℕ) := Mat (modulus k) (dimension k) (countCols k)
abbrev Row (k : ℕ) := Vec (modulus k) (countCols k)

noncomputable def reorder (k : ℕ) : MatrixIn k ≃ Challenge k where
  toFun A i j := A j ((order k).symm i)
  invFun C := Matrix.of fun j i ↦ C (order k i) j
  left_inv A := by ext; simp
  right_inv C := by funext i j; simp

def limit (k : ℕ) := countCols k * (narrowPrecision k * wideRadius k)

theorem cancelNoise (k : ℕ) (A : MatrixIn k) (u : System.Vec k)
    (hu : solves k (reorder k A) u) (s : Fin (dimension k) → ZMod (modulus k))
    (e : Row k) (he : ∀ j, mag (e j) ≤ narrowPrecision k) :
    mag ((vecMul s A + e) ⬝ᵥ (u ∘ order k)) ≤ limit k := by
  have hz : A *ᵥ (u ∘ order k) = 0 := by
    refine Eq.trans ?_ hu.2.2
    funext j
    change (∑ i, A j i * u (order k i)) = ∑ c, A j ((order k).symm c) * u c
    exact Fintype.sum_equiv (order k) (fun i ↦ A j i * u (order k i))
      (fun c ↦ A j ((order k).symm c) * u c) (by intro i; simp)
  rw [add_dotProduct,← dotProduct_mulVec,hz,dotProduct_zero,zero_add]
  unfold mag dotProduct
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ (centeredRepr_mul_natAbs_le _ _).trans
    (Nat.mul_le_mul (he i) (hu.2.1 (order k i))))).trans ?_
  simp [limit]


variable (k : ℕ) (T : Solver k)

noncomputable def test (x : MatrixIn k × Row k) :=
  let u := T (reorder k x.1)
  decide (solves k (reorder k x.1) u ∧ mag (x.2 ⬝ᵥ (u ∘ order k)) ≤ limit k)

abbrev problem := binary (dimension k) (countCols k) (narrow k)

noncomputable def yes (A : MatrixIn k) : ℝ :=
  if solves k (reorder k A) (T (reorder k A)) then 1 else 0

theorem reindex : score k T = expectation ($ᵗ MatrixIn k) (yes k T) := by
  rw [score,SquaredBias.expectation_uniform_eq_sum_div,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_eq_sum_div_card]
  exact (Fintype.expect_equiv (reorder k) _ _ fun _ ↦ rfl).symm

local notation "run" => (fun x ↦ pure (test k T x) : MatrixIn k × Row k → ProbComp Bool)

theorem accepts (A : MatrixIn k) (b : Row k) :
    Pr[= true | (run) (A,b)].toReal =
      yes k T A * close (limit k) (T (reorder k A) ∘ order k) b := by
  by_cases h : solves k (reorder k A) (T (reorder k A)) <;>
    by_cases g : mag (b ⬝ᵥ (T (reorder k A) ∘ order k)) ≤ limit k <;>
      simp [test,yes,close,probOutput_pure,h,g]

theorem real_score :
    Pr[= true | LearningWithErrors.realExperiment (problem k) (run)].toReal = score k T := by
  rw [reindex]
  simp only [LearningWithErrors.realExperiment,problem,LearningWithErrors.distr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext A
  rw [PartialSearch.event,← expectation_const ($ᵗ (Fin (dimension k) → Bool)) (yes k T A)]
  apply congrArg (expectation _)
  funext s
  rw [PartialSearch.event,← expectation_const (ProbComp.sampleIID (countCols k) (narrow k))
    (yes k T A)]
  apply expectation_congr_on_support
  intro e he
  rw [accepts]
  by_cases hu : solves k (reorder k A) (T (reorder k A))
  · have hb := cancelNoise k A _ hu (binaryEmbed s) e (fun j ↦ narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j))
    rw [close,ite_eq_left hb,mul_one]
  simp [yes,hu]

theorem random_score (hk : 8 * limit k < modulus k) :
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (run)].toReal ≤
      (1/2:ℝ) * score k T := by
  rw [reindex,← expectation_const_mul]
  simp only [LearningWithErrors.randomExperiment,problem,LearningWithErrors.uniformDistr,
    binary,embeddedBatchProblem,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  simp_rw [accepts]
  rw [expectation_const_mul]
  by_cases hu : solves k (reorder k A) (T (reorder k A))
  · have hn : T (reorder k A) ∘ order k ≠ 0 := by
      intro h
      apply hu.1
      funext j
      obtain ⟨i,rfl⟩ := (order k).surjective j
      exact congrFun h i
    simp only [yes,hu,ite_true,one_mul,mul_one]
    exact half _ hn _ hk
  simp [yes,hu]

theorem finite_bound (hk : 8 * limit k < modulus k) :
    score k T ≤ 2 * LearningWithErrors.realAdvantage (problem k) (run) := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,real_score]
  have hb := random_score k T hk
  linarith [le_abs_self (score k T -
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (run)].toReal)]

theorem room : ∀ᶠ j in Filter.atTop, 8 * limit j < modulus j := by
  let D : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  filter_upwards [eventually_polynomial_lt (8 * ((1 + (D + ((D + 1)*(Polynomial.X+1)^2 + 2*Polynomial.X + 1))) *
    (Polynomial.X+1)^4)), Filter.eventually_ge_atTop 1] with j h hj
  simp only [D,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_pow] at h
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hc : countCols j = 1+(dimension j+publicSamples j) := by
    simp only [countCols,System.Coord,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  rw [← radius_eq j hj,limit,← Nat.mul_assoc (countCols j),← Nat.mul_assoc,hc]
  apply Nat.mul_lt_mul_of_pos_right _ (by unfold wideRadius GSWOneCircular.weight radius; positivity)
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0<2)
    (show j ≤ scale j by unfold scale; omega))
  unfold publicSamples GSWQuadraticPreimageParameters.growth narrowPrecision
  rw [hn]
  exact h


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
