import FormalProof4FHE.LWE.GSWOneCircularWeightedScale
import FormalProof4FHE.LWE.GSWOneCircularHigh

/-! # Absorbing the weighted quadratic term with one hidden row -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSelfKey
open FormalProof4FHE.BlockBinary (matrixMaskProblem)

section Generic
variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (K : Test q n (n.choose 2)) (i : Fin d) (a : ℕ)
local notation "R" => Nat.choose n 2
local notation "XMat" => Errors q n (n.choose 2)
local notation "HMat" => Matrix (Fin d) (Index n) (ZMod q)
local notation "BMat" => Matrix (Index n) (Index n) (ZMod q)
local notation "MP" => matrixMaskProblem (n+n.choose 2) d (n.choose 2) χ

def driver (c : ZMod q) (X : HMat × XMat) := do
  let s ← $ᵗ (Fin n → Bool)
  let e ← ProbComp.sampleIID R χ
  K (X.2, features a s ᵥ* X.2 + e + c • X.1.row i)

def reduction (X : BatchTranscript (ZMod q) n (n.choose 2)) := do
  let H ← $ᵗ HMat
  let B ← $ᵗ BMat
  K (FreeMask.split.symm (B, rows.symm X.1), X.2 + (2:ZMod q)^a • H.row i)

omit [NeZero q] in
theorem absorb (s : Fin n → Bool) (B : BMat) (H : HMat) :
    (2:ZMod q)^a • (H + vecMulVec (Row.pivot i) (High.offset s ᵥ* B)).row i =
    signal a s ᵥ* B + (2:ZMod q)^a • H.row i := by
  have he : signal (q := q) a s = (2:ZMod q)^a • High.offset s := by
    funext j
    simp only [signal, High.offset, Pi.smul_apply, smul_eq_mul]
    split <;> ring
  rw [he, smul_vecMul]
  funext j
  simp [Row.pivot, row_apply, vecMulVec_apply, mul_add, add_comm]

theorem real_law :
    evalDist (LearningWithErrors.randomExperiment MP (driver χ K i a (2^a))) =
    evalDist (LearningWithErrors.realExperiment (binary n R χ) (reduction K i a)) := by
  simp only [LearningWithErrors.randomExperiment, matrixMaskProblem, LearningWithErrors.uniformDistr,
    LearningWithErrors.realExperiment, binary, embeddedBatchProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, driver, reduction]
  rw [evalDist_bind_bind_swap, ← evalDist_bind_bijective_uniform_cross
    FreeMask.split.symm FreeMask.split.symm.bijective, FreeMask.separate]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [Restriction.rotate]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [Restriction.rotate]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective (vecMulVec (Row.pivot i) (High.offset s ᵥ* B)))]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  simp only [linear, Equiv.symm_apply_apply, absorb, add_assoc, add_left_comm, add_comm]

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary n R χ) (reduction K i a)) =
    evalDist (LearningWithErrors.randomExperiment (weighted χ n R a) K) := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, binary,
    embeddedBatchProblem, weighted, reduction, bind_assoc, pure_bind]
  rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross
    FreeMask.split.symm FreeMask.split.symm.bijective, FreeMask.separate, evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ HMat) (by simp)]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  simp only [Equiv.symm_apply_apply]
  exact evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective ((2:ZMod q)^a • H.row i))
    (fun y ↦ K (FreeMask.split.symm (B,A),y))

theorem zero_law :
    evalDist (LearningWithErrors.randomExperiment MP (driver χ K i a 0)) =
      evalDist (LearningWithErrors.realExperiment (weighted χ n R a) K) := by
  have he : driver χ K i a 0 = active (d := d) χ K a := by
    funext X
    simp [driver, active]
  rw [he, active_uniform]

noncomputable def rate (c : ZMod q) :=
  Pr[= true | LearningWithErrors.realExperiment MP (driver χ K i a c)].toReal

private theorem chain (a b c d e : ℝ) :
    |(|a-e| - |b-c|)| ≤ |b-a| + |c-d| + |d-e| := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show a-e-(b-c) = ((a-b)+(c-d))+(d-e) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_sub_comm _ _).le le_rfl)) le_rfl)

theorem comparison [NeZero (n+n.choose 2)] :
    |LearningWithErrors.realAdvantage (weighted χ n R a) K -
      (|rate χ K i a 0 - rate χ K i a (2^a)|)| ≤
    rowCost χ (driver χ K i a 0) + rowCost χ (driver χ K i a (2^a)) +
      LearningWithErrors.realAdvantage (binary n R χ) (reduction K i a) := by
  unfold rowCost
  rw [← mask_cost, ← mask_cost, advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage rate
  rw [probOutput_congr rfl (zero_law χ K i a), probOutput_congr rfl (real_law χ K i a),
    probOutput_congr rfl (uniform_law χ K i a)]
  exact chain _ _ _ _ _


def inject (c : ZMod q) (v : Vec q d) (X : HMat × XMat) := do
  let s ← $ᵗ (Fin n → Bool)
  let e ← ProbComp.sampleIID R χ
  K (X.2, features a s ᵥ* X.2 + e + c • (v ᵥ* X.1))

theorem rotate (c : ZMod q) (v : Vec q d) (hv : IsUnit (v i)) :
    evalDist (LearningWithErrors.realExperiment MP (driver χ K i a c)) =
      evalDist (LearningWithErrors.realExperiment MP (inject χ K a c v)) := by
  let P := Row.change i v
  let U := Row.undo i v
  have hu : P * U = 1 := Row.inverse i v hv
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm HMat := {
    toFun := fun H ↦ P * H
    invFun := fun H ↦ U * H
    left_inv := fun H ↦ by simp [← Matrix.mul_assoc, hr]
    right_inv := fun H ↦ by simp [← Matrix.mul_assoc, hu] }
  let f : Equiv.Perm (Seed q n d) := {
    toFun := fun C ↦ C * U
    invFun := fun C ↦ C * P
    left_inv := fun C ↦ by simp [Matrix.mul_assoc, hr]
    right_inv := fun C ↦ by simp [Matrix.mul_assoc, hu] }
  simp only [LearningWithErrors.realExperiment, matrixMaskProblem, LearningWithErrors.distr,
    bind_assoc, pure_bind, driver, inject]
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross f f.bijective]
  refine evalDist_bind_congr' _ fun C ↦ ?_
  have eq : f C * e H = C * H := by
    change C * U * (P * H) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hr, Matrix.one_mul]
  have eh : (e H).row i = v ᵥ* H := by
    have h := congrArg (fun w ↦ w ᵥ* H) (Row.act i v)
    simp only [Row.pivot, single_vecMul, one_smul] at h
    exact h
  simp only [eq, eh]

end Generic

attribute [local instance] Retain.full_ne

variable (O : ∀ k, ViewObserver k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "I" => Fin (size k)
local notation "MP" => matrixMaskProblem (D+R) (size k) R (narrow k)

def length := 2 * scale k

noncomputable def stage (i : I) (j : ℕ) :=
  rate (narrow k) (derived k O) i (cutoff k) (2^(cutoff k + j))

noncomputable def gap (i : I) :=
  |𝔼 j : Fin (length k), (stage O k i (j.val+1) - stage O k i j.val)|

theorem telescope (hk : 1 ≤ k) (i : I) :
    (length k : ℝ) * gap O k i =
      |rate (narrow k) (derived k O) i (cutoff k) 0 -
       rate (narrow k) (derived k O) i (cutoff k) (2^cutoff k)| := by
  have hp : 0 < (length k : ℝ) := by unfold length scale; positivity
  have he : (2:ZMod Q)^(cutoff k + length k) = 0 := by
    have ht : 2 ≤ scale k := by unfold scale; omega
    unfold cutoff length
    rw [Nat.sub_add_cancel (by nlinarith : 2 * scale k ≤ scale k ^ 2)]
    have h := ZMod.natCast_self (modulus k)
    simpa [modulus] using h
  rw [gap, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun j ↦ stage O k i (j+1) - stage O k i j),
    Finset.sum_range_sub, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  simp only [stage, he, add_zero]

local notation "V" => Vec Q (size k)

local instance length_ne : NeZero (length k) := ⟨by unfold length scale; omega⟩

noncomputable def branch (i : I) (u : V) (b : Bool) := do
  let j ← $ᵗ Fin (length k)
  let c := (2:ZMod Q)^(cutoff k + j.val)
  let v := (2:ZMod Q) • u + if b then Row.pivot i else 0
  LearningWithErrors.realExperiment MP (inject (narrow k) (derived k O) (cutoff k) c v)

noncomputable def bitGap (i : I) (u : V) :=
  (branch O k i u false).boolDistAdvantage (branch O k i u true)

theorem bit_eq (i : I) (u : V) (hu : u i = 1) :
    bitGap O k i u = gap O k i := by
  have h2 : IsUnit (u i) := by rw [hu]; exact isUnit_one
  have h3 : IsUnit (((2:ZMod Q) • u + Row.pivot i : V) i) := by
    have h : IsUnit (3 : ZMod Q) := by
      have ht : IsUnit ((3:ℕ) : ZMod Q) := by
        rw [ZMod.isUnit_iff_coprime, modulus]
        exact (by decide : Nat.Coprime 3 2).pow_right _
      simpa using ht
    simpa [Pi.smul_apply, Row.pivot, hu, show (2:ZMod Q)+1 = 3 by norm_num] using h
  unfold bitGap ProbComp.boolDistAdvantage branch gap
  rw [Projection.average, Projection.average, ← Finset.expect_sub_distrib]
  apply congrArg abs
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  simp only [Bool.false_eq_true, ite_false, add_zero, ite_true, stage, rate,
    ← Nat.add_assoc, pow_succ]
  rw [probOutput_congr rfl (rotate (narrow k) (derived k O) i (cutoff k)
      ((2:ZMod Q)^(cutoff k + j.val) * 2) u h2),
    probOutput_congr rfl (rotate (narrow k) (derived k O) i (cutoff k)
      ((2:ZMod Q)^(cutoff k + j.val)) _ h3)]
  have hd (c : ZMod Q) : inject (narrow k) (derived k O) (cutoff k) c ((2:ZMod Q) • u) =
      inject (narrow k) (derived k O) (cutoff k) (c*2) u := by
    funext X
    simp only [inject, smul_vecMul, mul_smul]
  rw [hd]

noncomputable def fullCost (i : I) :=
  LearningWithErrors.realAdvantage (binary D R (narrow k))
    (reduction (derived k O) i (cutoff k))

noncomputable def test (i : I) (c : ZMod Q) : Driver k :=
  driver (narrow k) (derived k O) i (cutoff k) c

theorem finite (hk : 1 ≤ k) (i : I) :
    |LearningWithErrors.realAdvantage (problem k) (derived k O) -
      (length k : ℝ) * gap O k i| ≤
    rowCost (narrow k) (test O k i 0) +
    rowCost (narrow k) (test O k i (2^cutoff k)) + fullCost O k i := by
  rw [telescope O k hk]
  exact comparison (narrow k) (derived k O) i (cutoff k)

theorem circular_iff_bit (i : ∀ k, Fin (size k)) (u : ∀ k, Vec (modulus k) (size k))
    (hu : ∀ k, u k (i k) = 1)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (test O k (i k) 0)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (test O k (i k) (2^cutoff k))))
    (hc : negligible (fun k ↦ ENNReal.ofReal (fullCost O k (i k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (bitGap O k (i k) (u k))) := by
  rw [circular_iff_weighted O hz]
  simp_rw [fun j ↦ bit_eq O j (i j) (u j) (hu j)]
  let f := fun j ↦ LearningWithErrors.realAdvantage (problem j) (derived j O)
  have h : negligible (fun j ↦ ENNReal.ofReal |f j - (length j : ℝ) * gap O j (i j)|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (negligible_ofReal_add (rows_negligible _ hr) (rows_negligible _ hi)) hc)
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    exact ENNReal.ofReal_le_ofReal (finite O j hj (i j))
  change negligible (fun j ↦ ENNReal.ofReal (f j)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro j
    have hp : (1:ℝ) ≤ length j := by
      exact_mod_cast (show 1 ≤ length j by unfold length scale; omega)
    refine ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left (show 0 ≤ gap O j (i j) from abs_nonneg _) hp).trans ?_)
    linarith [neg_le_abs (f j - (length j : ℝ) * gap O j (i j))]
  · intro hg
    let p : Polynomial ℕ := 2 * (Polynomial.X + 1)
    have hm : negligible (fun j ↦ ENNReal.ofReal (((p.eval j : ℕ) : ℝ) * gap O j (i j))) := by
      simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
        negligible_polynomial_mul hg p
    refine negligible_of_le ?_ (negligible_ofReal_add hm h)
    intro j
    have hp : p.eval j = length j := by simp [p, length, scale]
    rw [hp]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f j - (length j : ℝ) * gap O j (i j))])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow
