import FormalProof4FHE.LWE.GSWOneCircularWeightedExtract

/-! # One residual comparison for the weighted-secret reduction -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open FormalProof4FHE.BlockBinary (matrixMaskProblem matrixErrorSampler
  matrixMask_advantage_eq_card_mul_randomRowLWE randomRowHybridReduction)

variable {n q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))

def shift (L : BatchTranscript (ZMod q) d m → ProbComp Bool)
    (X : BatchTranscript (ZMod q) d m) := do
  let b ← $ᵗ Vec q d
  L (X.1, b ᵥ* X.1 + X.2)

theorem binary_cost (L : BatchTranscript (ZMod q) d m → ProbComp Bool) :
    LearningWithErrors.realAdvantage (batchProblem d m ($ᵗ Vec q d) χ) L =
      LearningWithErrors.realAdvantage (binary d m χ) (shift L) := by
  rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  have hr : evalDist (LearningWithErrors.realExperiment (binary d m χ) (shift L)) =
      evalDist (LearningWithErrors.realExperiment (batchProblem d m ($ᵗ Vec q d) χ) L) := by
    simp only [LearningWithErrors.realExperiment, binary, embeddedBatchProblem,
      LearningWithErrors.distr, batchProblem, bind_assoc, pure_bind, shift]
    refine evalDist_bind_congr' _ fun H ↦ ?_
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ (Fin d → Bool)) (by simp)]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _
      (AddGroup.addRight_bijective (binaryEmbed (R := ZMod q) s))]
    rw [evalDist_bind_bind_swap]
    simp only [add_vecMul, add_assoc]
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d m χ) (shift L)) =
      evalDist (LearningWithErrors.randomExperiment (batchProblem d m ($ᵗ Vec q d) χ) L) := by
    simp only [LearningWithErrors.randomExperiment, binary, embeddedBatchProblem,
      LearningWithErrors.uniformDistr, batchProblem, bind_assoc, pure_bind, shift]
    refine evalDist_bind_congr' _ fun H ↦ ?_
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Vec q d) (by simp)]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective (b ᵥ* H))
      (fun y ↦ L (H,y))
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu]

variable (K : Test q n m)
local notation "N" => n + n.choose 2
local notation "Z" => matrixErrorSampler (n + n.choose 2) m χ
local notation "MP" => matrixMaskProblem (n + n.choose 2) d m χ
local notation "Pair" => Matrix (Fin d) (Fin m) (ZMod q) × Errors q n m

def active (a : ℕ) (X : Pair) := do
  let s ← $ᵗ (Fin n → Bool)
  let e ← ProbComp.sampleIID m χ
  K (X.2, features a s ᵥ* X.2 + e)

def inactive (X : Pair) := do
  let y ← $ᵗ Vec q m
  K (X.2,y)

def weighted (n m a : ℕ) :=
  embeddedBatchProblem (n+n.choose 2) m ($ᵗ (Fin n → Bool))
    (features (q := q) a) χ

theorem active_uniform (a : ℕ) :
    evalDist (LearningWithErrors.randomExperiment MP (active χ K a)) =
      evalDist (LearningWithErrors.realExperiment (weighted χ n m a) K) := by
  simp only [LearningWithErrors.randomExperiment, matrixMaskProblem, LearningWithErrors.uniformDistr,
    LearningWithErrors.realExperiment, weighted, embeddedBatchProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, active]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem inactive_uniform (a : ℕ) :
    evalDist (LearningWithErrors.randomExperiment MP (inactive K)) =
      evalDist (LearningWithErrors.randomExperiment (weighted χ n m a) K) := by
  simp only [LearningWithErrors.randomExperiment, matrixMaskProblem, LearningWithErrors.uniformDistr,
    weighted, embeddedBatchProblem, bind_assoc, pure_bind, inactive]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem inactive_real :
    evalDist (LearningWithErrors.realExperiment MP (inactive K)) =
      evalDist (blind Z K d) := by
  simp only [LearningWithErrors.realExperiment, matrixMaskProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, inactive, blind, finish]
  refine evalDist_bind_congr' _ fun H ↦ evalDist_bind_congr' _ fun C ↦ ?_
  rw [evalDist_bind_bind_swap]

def withError (d a : ℕ) := do
  let C ← $ᵗ Seed q n d
  let s ← $ᵗ (Fin n → Bool)
  let H ← $ᵗ Matrix (Fin d) (Fin m) (ZMod q)
  let e ← ProbComp.sampleIID m χ
  let E ← Z
  K (C * H + E, hash a C s ᵥ* H + features a s ᵥ* E + e)

noncomputable def residual (d a : ℕ) :=
  (withError χ K d a).boolDistAdvantage (compressed χ Z K d a)

theorem active_real (a : ℕ) :
    evalDist (LearningWithErrors.realExperiment MP (active χ K a)) =
      evalDist (withError χ K d a) := by
  simp only [LearningWithErrors.realExperiment, matrixMaskProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, active, withError, hash, vecMul_add, vecMul_vecMul]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun C ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]

def row (L : Pair → ProbComp Bool) [NeZero (n+n.choose 2)] :=
  shift (randomRowHybridReduction (n+n.choose 2) d m χ L)

theorem mask_cost [NeZero (n+n.choose 2)] (L : Pair → ProbComp Bool) :
    LearningWithErrors.realAdvantage MP L =
      (↑(n+n.choose 2 : ℕ) : ℝ) *
        LearningWithErrors.realAdvantage (binary d m χ) (row χ L) := by
  rw [matrixMask_advantage_eq_card_mul_randomRowLWE, binary_cost]
  rfl

private theorem chain (a b c d e : ℝ) :
    |(|a-e| - |b-c|)| ≤ |b-a| + (|c-d| + |d-e|) := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show a-e-(b-c) = (a-b) + ((c-d)+(d-e)) by ring]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_sub_comm _ _)) (abs_add_le _ _))

noncomputable def rowCost [NeZero (n+n.choose 2)] (L : Pair → ProbComp Bool) :=
  (↑(n+n.choose 2 : ℕ) : ℝ) *
    LearningWithErrors.realAdvantage (binary d m χ) (row χ L)

theorem comparison [NeZero (n+n.choose 2)] (d a : ℕ) :
    |LearningWithErrors.realAdvantage (weighted χ n m a) K - residual χ K d a| ≤
      rowCost χ (active (d := d) χ K a) +
      ((loss q n d + LearningWithErrors.realAdvantage (binary d m χ) (liftTest Z K)) +
        rowCost χ (inactive (d := d) K)) := by
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (compression χ Z K d a) le_rfl))
  unfold rowCost
  rw [← mask_cost, ← mask_cost, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold residual ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (active_real (d := d) χ K a),
    probOutput_congr rfl (active_uniform (d := d) χ K a),
    probOutput_congr rfl (inactive_real (d := d) χ K),
    probOutput_congr rfl (inactive_uniform (d := d) χ K a)]
  exact chain _ _ _ _ _

section Family
variable (O : ∀ k, ViewObserver k)

local instance full_ne (k : ℕ) : NeZero (dimension k + (dimension k).choose 2) := ⟨by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have : 0 < scale k := by unfold scale; omega
  have : 0 < dimension k := hn.symm ▸ (by positivity : 0 < 2 * scale k ^ 5)
  omega⟩

abbrev Driver (k : ℕ) :=
  Matrix (Fin (size k)) (Fin (samples k)) (ZMod (modulus k)) ×
    Errors (modulus k) (dimension k) (samples k) → ProbComp Bool

def negligibleTest (L : ∀ k, BatchTranscript (ZMod (modulus k)) (size k) (samples k) →
    ProbComp Bool) : Prop :=
  negligible (fun k ↦ ENNReal.ofReal
    (LearningWithErrors.realAdvantage (binary (size k) (samples k) (narrow k)) (L k)))

theorem rows_negligible (L : ∀ k, Driver k)
    (h : negligibleTest (fun k ↦ row (narrow k) (L k))) :
    negligible (fun k ↦ ENNReal.ofReal (rowCost (narrow k) (L k))) := by
  let P : Polynomial ℕ := 2 * (Polynomial.X+1)^5 + (2 * (Polynomial.X+1)^5)^2
  unfold negligibleTest at h
  refine negligible_of_le ?_ (negligible_polynomial_mul h P)
  intro k
  have hp : P.eval k = dimension k + dimension k ^ 2 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hs : (dimension k).choose 2 ≤ dimension k ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.add_le_add_left hs _)) (advantage_nonneg _ _))

noncomputable def realDriver (k : ℕ) : Driver k :=
  active (narrow k) (derived k O) (cutoff k)
noncomputable def idealDriver (k : ℕ) : Driver k :=
  inactive (derived k O)
noncomputable def shortTest (k : ℕ) :=
  liftTest (d := size k)
    (matrixErrorSampler (dimension k + (dimension k).choose 2) (samples k) (narrow k))
    (derived k O)

noncomputable def remaining (k : ℕ) :=
  residual (narrow k) (derived k O) (size k) (cutoff k)

theorem circular_iff_residual
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (realDriver O k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (idealDriver O k)))
    (ht : negligibleTest (shortTest O)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remaining O k)) := by
  rw [circular_iff_weighted O hz]
  let f := fun k ↦ LearningWithErrors.realAdvantage (problem k) (derived k O)
  have h : negligible (fun k ↦ ENNReal.ofReal |f k - remaining O k|) := by
    unfold negligibleTest at ht
    refine negligible_of_le ?_ (negligible_ofReal_add (rows_negligible _ hr)
      (negligible_ofReal_add (negligible_ofReal_add negligible_loss ht) (rows_negligible _ hi)))
    intro k
    exact ENNReal.ofReal_le_ofReal (comparison (narrow k) (derived k O) (size k) (cutoff k))
  change negligible (fun k ↦ ENNReal.ofReal (f k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (f k - remaining O k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f k - remaining O k)])

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract
