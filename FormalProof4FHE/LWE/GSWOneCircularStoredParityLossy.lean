import FormalProof4FHE.LWE.GSWOneCircularStoredParityAffine
import FormalProof4FHE.LWE.GSWOneCircularWeightedResidual

/-! # Compressing the linear part of the full native recovery game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy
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
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)

def check (s : Secret k) (A : AType) (b : Body k) := do
  let e ← ProbComp.sampleIID M (fresh k)
  return decide (f (storeTranscript (native k)
    (A,b + e + signal (native k) (publicSamples k) s)) = s)

def driver (X : HType × AType) := do
  let s ← $ᵗ Secret k
  check k f s X.2 (binaryEmbed s ᵥ* X.2)

def game := do
  let H ← $ᵗ HType
  let C ← $ᵗ CType
  let E ← Z
  let s ← $ᵗ Secret k
  check k f s (C * H + E) ((binaryEmbed s ᵥ* C) ᵥ* H)

theorem random (F : ∀ j, Guess j) :
    Pr[= true | LearningWithErrors.randomExperiment MP (driver k (F k))].toReal = wins k (F k) := by
  rw [diagonal F k]
  have he : evalDist (LearningWithErrors.randomExperiment MP (driver k (F k))) =
      evalDist (source k >>= fun x ↦ pure (decide (F k (storeTranscript (native k)
        (x.2 + actual k x)) = x.1))) := by
    simp only [LearningWithErrors.randomExperiment,matrixMaskProblem,LearningWithErrors.uniformDistr,
      driver,bind_assoc,pure_bind]
    refine Eq.trans (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ HType) (by simp) (do
        let A ← $ᵗ AType
        let s ← $ᵗ Secret k
        check k (F k) s A (binaryEmbed s ᵥ* A))) ?_
    rw [evalDist_bind_bind_swap]
    simp only [source,Pair.instanceDraw,bind_assoc,pure_bind]
    refine evalDist_bind_congr' _ fun s ↦ evalDist_bind_congr' _ fun A ↦ ?_
    simp only [check,actual,Prod.mk_add_mk,add_zero]
  rw [probOutput_congr rfl he,PartialSearch.event]
  apply congrArg (expectation _)
  funext x
  simp [reward,probOutput_pure,apply_ite ENNReal.toReal]

noncomputable def noise := Reduction.loss M (wideRadius k) (retries k) (N * narrowPrecision k)

theorem small (s : Secret k) (E : AType) (he : E ∈ support Z) (j : Fin M) :
    (LatticeCrypto.centeredRepr ((binaryEmbed s ᵥ* E) j)).natAbs ≤ N * narrowPrecision k := by
  have h : (binaryEmbed s ᵥ* E) j =
      Recycle.mix (fun i ↦ E i j) (fun _ : Fin 1 ↦ s) 0 := by
    simp only [vecMul,dotProduct,binaryEmbed,Recycle.mix,LeftoverHash.binarySubsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases s i <;> simp
  rw [h]
  refine Recycle.mix_bound _ _ ?_ _ _
  intro i
  unfold matrixErrorSampler at he
  rw [support_map] at he
  obtain ⟨F,hF,rfl⟩ := he
  exact narrow_support_bound k _ (mem_support_mOfFn_apply _ _ _
    (mem_support_mOfFn_apply _ _ F hF i) j)

theorem flood {q m : ℕ} [NeZero q] (r t B : ℕ) (x v : Fin m → ZMod q)
    (h : ∀ j, (LatticeCrypto.centeredRepr (v j)).natAbs ≤ B)
    (K : (Fin m → ZMod q) → ProbComp Bool) :
    tvDist (ProbComp.sampleIID m (UniformInterval.sample q r t) >>= fun e ↦ K (x + v + e))
      (ProbComp.sampleIID m (UniformInterval.sample q r t) >>= fun e ↦ K (x + e)) ≤
        Reduction.loss m r t B := by
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum m (UniformInterval.sample q r t) v
  have hd := (tvDist_bind_right_le (fun e ↦ K (x + e)) _ _).trans hi
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at hd
  simp only [add_assoc]
  refine hd.trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin m, ((B : ℝ) / (2 * r + 1) +
    2 * (1 / 2 : ℝ) ^ t)) ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun j _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hh := h j
  gcongr

theorem absorb (s : Secret k) (A E : AType) (he : E ∈ support Z) (b : Body k) :
    tvDist (check k f s A (b + binaryEmbed s ᵥ* E)) (check k f s A b) ≤ noise k := by
  exact flood (wideRadius k) (retries k) _ b _ (small k s E he)
    (fun y ↦ pure (decide (f (storeTranscript (native k)
      (A,y + signal (native k) (publicSamples k) s)) = s)))

theorem remove :
    tvDist (LearningWithErrors.realExperiment MP (driver k f)) (game k f) ≤ noise k := by
  simp only [LearningWithErrors.realExperiment,matrixMaskProblem,LearningWithErrors.distr,
    driver,game,bind_assoc,pure_bind,vecMul_add,vecMul_vecMul]
  apply tvDist_bind_left_le_const'
  intro H
  apply tvDist_bind_left_le_const'
  intro C
  apply tvDist_bind_left_le_const
  intro E he
  apply tvDist_bind_left_le_const'
  intro s
  exact absorb k f s _ E he _

local instance dim_ne (j : ℕ) : NeZero (dimension j) := ⟨by
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]⟩

def test := shift (randomRowHybridReduction N D M (narrow k) (driver k f))

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary D M (narrow k)) (test k f)

noncomputable def score := Pr[= true | game k f].toReal

theorem finite (F : ∀ j, Guess j) :
    |wins k (F k) - score k (F k)| ≤ N * cost k (F k) + noise k := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (remove k (F k))
  have hm : LearningWithErrors.realAdvantage MP (driver k (F k)) = N * cost k (F k) := by
    rw [matrixMask_advantage_eq_card_mul_randomRowLWE,binary_cost]
    rfl
  rw [← hm,advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,random,abs_sub_comm
    _ (wins k (F k))]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl h)

noncomputable def poly : Polynomial ℕ := 2 * (Polynomial.X + 1)^5

theorem poly_eval : poly.eval k = N := by
  simp [poly,dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]

theorem negligible_noise : negligible (fun j ↦ ENNReal.ofReal (noise j)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul native_overhead_negligible poly)
  intro j
  rw [poly_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold noise overhead Reduction.loss count
  rw [mul_left_comm (dimension j : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  conv_rhs => rw [mul_add,← mul_div_assoc]
  apply add_le_add
  · rw [Nat.cast_mul]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (dimension j)))

theorem equivalent (F : ∀ j, Guess j)
    (h : negligible (fun j ↦ ENNReal.ofReal (cost j (F j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (score j (F j))) := by
  have hc : negligible (fun j ↦ ENNReal.ofReal ((dimension j : ℝ) * cost j (F j))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul h poly)
    intro j
    rw [poly_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hd : negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - score j (F j)|) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hc negligible_noise)
    exact fun j ↦ ENNReal.ofReal_le_ofReal (finite j F)
  constructor
  · intro hw
    refine negligible_of_le ?_ (negligible_ofReal_add hw hd)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (wins j (F j) - score j (F j))])
  · intro hs
    refine negligible_of_le ?_ (negligible_ofReal_add hs hd)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (wins j (F j) - score j (F j))])

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

theorem circular_iff (hl : Hard dimension)
    (hr : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun x ↦ F j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (cost j (F j)))) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun x ↦ F j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (score j (F j))) := by
  rw [circular_iff_oneWay hl]
  exact ⟨fun h B F hf ↦ (equivalent F (hr B F hf)).mp (h B F hf),
    fun h B F hf ↦ (equivalent F (hr B F hf)).mpr (h B F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy
