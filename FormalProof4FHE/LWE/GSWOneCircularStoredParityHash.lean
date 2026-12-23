import FormalProof4FHE.LWE.GSWOneCircularStoredParityLossy

/-! # The independent short secret in the full stored-key recovery game -/
open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Hash
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary (matrixMaskProblem matrixErrorSampler
  matrixMask_advantage_eq_card_mul_randomRowLWE randomRowHybridReduction)
open TFHE.Native.KeySwitchRecovery (mem_support_mOfFn_apply)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Z" => matrixErrorSampler N M (narrow k)


def independent := do
  let H ← $ᵗ HType
  let C ← $ᵗ CType
  let E ← Z
  let s ← $ᵗ Secret k
  let z ← $ᵗ (Fin D → R)
  check k f s (C * H + E) (z ᵥ* H)

def finish (A : AType) (b : Body k) := do
  let s ← $ᵗ Secret k
  check k f s A b

def observe (X : HType × Body k) := do
  let C ← $ᵗ CType
  let E ← Z
  finish k f (C * X.1 + E) X.2

def problem := batchProblem D M ($ᵗ (Fin D → R)) (narrow k)

theorem clean :
    tvDist (LearningWithErrors.realExperiment (problem k) (observe k f))
      (independent k f) ≤ noise k := by
  simp only [LearningWithErrors.realExperiment,problem,batchProblem,LearningWithErrors.distr,
    observe,finish,independent,bind_assoc,pure_bind]
  apply tvDist_bind_left_le_const'
  intro H
  have he : ∀ (g : CType → AType → Secret k → (Fin D → R) → ProbComp Bool),
      evalDist (do
        let C ← $ᵗ CType
        let E ← Z
        let s ← $ᵗ Secret k
        let z ← $ᵗ (Fin D → R)
        g C E s z) =
      evalDist (do
        let z ← $ᵗ (Fin D → R)
        let C ← $ᵗ CType
        let E ← Z
        let s ← $ᵗ Secret k
        g C E s z) := by
    intro g
    conv_rhs => rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun C ↦ ?_
    conv_rhs => rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun E ↦ ?_
    rw [evalDist_bind_bind_swap]
  unfold tvDist
  rw [he (fun C E s z ↦ check k f s (C * H + E) (z ᵥ* H))]
  apply tvDist_bind_left_le_const'
  intro z
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID M (narrow k)) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const'
  intro E
  apply tvDist_bind_left_le_const'
  intro s
  refine flood (wideRadius k) (retries k) (N * narrowPrecision k) (z ᵥ* H) e ?_
    (fun y ↦ pure (decide (f (storeTranscript (native k)
      (C * H + E,y + signal (native k) (publicSamples k) s)) = s)))
  intro j
  exact (narrow_support_bound k _ (mem_support_mOfFn_apply _ _ e he j)).trans
    (Nat.le_mul_of_pos_left _ (by have := dimension_ge k; omega))

theorem blind (A : AType) :
    evalDist (($ᵗ Body k) >>= finish k f A) =
    evalDist (do
      let b ← $ᵗ Body k
      let s ← $ᵗ Secret k
      return decide (f (storeTranscript (native k) (A,b)) = s)) := by
  unfold finish check
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID M (fresh k)) (by simp)]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  simp only [add_assoc]
  exact evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective (e + signal (native k) (publicSamples k) s))
    (fun b ↦ pure (decide (f (storeTranscript (native k) (A,b)) = s)))

theorem chance (s : Secret k) :
    Pr[= true | (do
      let t ← $ᵗ Secret k
      return decide (s = t) : ProbComp Bool)].toReal = (1/2:ℝ)^N := by
  rw [probOutput_bind_eq_sum_fintype]
  simp [probOutput_pure,probOutput_uniformSample,Secret,Bits,one_div]

theorem random_score :
    Pr[= true | LearningWithErrors.randomExperiment (problem k) (observe k f)].toReal =
      (1/2:ℝ)^N := by
  simp only [LearningWithErrors.randomExperiment,problem,batchProblem,LearningWithErrors.uniformDistr,
    observe,bind_assoc,pure_bind]
  rw [PartialSearch.event]
  rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^N)]
  apply congrArg (expectation _)
  funext H
  rw [probOutput_congr rfl (evalDist_bind_bind_swap _ _ _),PartialSearch.event,
    ← expectation_const ($ᵗ CType) ((1/2:ℝ)^N)]
  apply congrArg (expectation _)
  funext C
  rw [probOutput_congr rfl (evalDist_bind_bind_swap _ _ _),PartialSearch.event,
    ← expectation_const Z ((1/2:ℝ)^N)]
  apply congrArg (expectation _)
  funext E
  rw [probOutput_congr rfl (blind k f (C * H + E)),PartialSearch.event,
    ← expectation_const ($ᵗ Body k) ((1/2:ℝ)^N)]
  apply congrArg (expectation _)
  funext b
  exact chance k _

noncomputable def independentCost :=
  LearningWithErrors.realAdvantage (binary D M (narrow k)) (shift (observe k f))

noncomputable def gap := (game k f).boolDistAdvantage (independent k f)

theorem bound :
    Pr[= true | independent k f].toReal ≤
      (1/2:ℝ)^N + independentCost k f + noise k := by
  have ha := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (clean k f)
  have hb : LearningWithErrors.realAdvantage (problem k) (observe k f) =
      independentCost k f := binary_cost _ _
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,random_score] at hb
  linarith [neg_le_abs (Pr[= true | LearningWithErrors.realExperiment (problem k)
    (observe k f)].toReal - Pr[= true | independent k f].toReal),
    le_abs_self (Pr[= true | LearningWithErrors.realExperiment (problem k)
    (observe k f)].toReal - (1/2:ℝ)^N)]

theorem small_chance :
    negligible (fun j ↦ ENNReal.ofReal ((1/2:ℝ)^(dimension j))) := by
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have ht : scale j ^ 1 ≤ scale j ^ 5 :=
    Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
  rw [pow_one] at ht
  unfold scale at *
  omega

theorem gap_iff (F : ∀ j, Guess j)
    (h : negligible (fun j ↦ ENNReal.ofReal (independentCost j (F j)))) :
    negligible (fun j ↦ ENNReal.ofReal (score j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (gap j (F j))) := by
  have hi : negligible (fun j ↦ ENNReal.ofReal (Pr[= true | independent j (F j)].toReal)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add
      (negligible_ofReal_add small_chance h) negligible_noise)
    exact fun j ↦ ENNReal.ofReal_le_ofReal (bound j (F j))
  unfold score gap ProbComp.boolDistAdvantage
  constructor
  · intro hs
    refine negligible_of_le ?_ (negligible_ofReal_add hs hi)
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ Pr[= true | independent j (F j)].toReal := ENNReal.toReal_nonneg
    have hq : 0 ≤ Pr[= true | game j (F j)].toReal := ENNReal.toReal_nonneg
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg hi)
    intro j
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp (le_abs_self _)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

theorem circular_iff_gap (hl : Hard dimension)
    (ht : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun x ↦ F j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (cost j (F j))) ∧
      negligible (fun j ↦ ENNReal.ofReal (independentCost j (F j)))) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun x ↦ F j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (gap j (F j))) := by
  rw [Lossy.circular_iff hl (fun B F h ↦ (ht B F h).1)]
  exact ⟨fun h B F hf ↦ (gap_iff F (ht B F hf).2).mp (h B F hf),
    fun h B F hf ↦ (gap_iff F (ht B F hf).2).mpr (h B F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Hash
