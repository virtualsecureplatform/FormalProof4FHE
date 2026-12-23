import FormalProof4FHE.LWE.GSWOneCircularWeightedGates

/-! # One external high-digit shift under ordinary binary LWE circuit hardness -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.External
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSelfKey
open FormalProof4FHE.BlockBinary (matrixMaskProblem)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small)
open IntervalCover.Circuit (HardAt)

variable (O : ∀ k, ViewObserver k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "HMat" => Matrix (Fin (size k)) (Triangle.Index D) (ZMod Q)
local notation "MP" => matrixMaskProblem (D+R) (size k) R (narrow k)

def first : Fin (size k) := ⟨0, by unfold size scale; positivity⟩

/-- The extra row is independent of every entry of the weighted challenge. -/
noncomputable def draw (c : ZMod Q) := do
  let X ← LearningWithErrors.distr (problem k)
  let H ← $ᵗ HMat
  derived k O (X.1, X.2 + c • H.row (first k))

theorem law (c : ZMod Q) :
    evalDist (draw O k c) =
    evalDist (LearningWithErrors.randomExperiment MP
      (driver (narrow k) (derived k O) (first k) (cutoff k) c)) := by
  simp only [draw, problem, LearningWithErrors.distr, embeddedBatchProblem,
    LearningWithErrors.randomExperiment, matrixMaskProblem, LearningWithErrors.uniformDistr,
    driver, bind_assoc, pure_bind]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]

noncomputable def gap :=
  (draw O k 0).boolDistAdvantage (draw O k (2^cutoff k))

theorem finite :
    |LearningWithErrors.realAdvantage (problem k) (derived k O) - gap O k| ≤
      fullCost O k (first k) := by
  rw [gap, fullCost, advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (law O k 0), probOutput_congr rfl (law O k (2^cutoff k)),
    probOutput_congr rfl (zero_law (narrow k) (derived k O) (first k) (cutoff k)),
    probOutput_congr rfl (real_law (narrow k) (derived k O) (first k) (cutoff k)),
    probOutput_congr rfl (uniform_law (narrow k) (derived k O) (first k) (cutoff k))]
  unfold problem
  unfold weighted
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

theorem circular_iff_gap {P : Polynomial ℕ} (hl : HardAt samples) (hd : Small O P) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (gap O k)) := by
  rw [circular_iff_weighted O (Gates.zero O hl hd)]
  have hc := Gates.full O hl hd first
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf hc)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (finite O j)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg hc)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (finite O j)])

local notation "Y" => Vec Q R

theorem uniform (F : Y → ProbComp Bool) :
    evalDist (($ᵗ HMat) >>= fun H ↦ F (H.row (first k))) =
    evalDist (($ᵗ Y) >>= F) := by
  conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Y) (by simp)]
  have he (u : Y) :
      evalDist (($ᵗ HMat) >>= fun H ↦ F (H.row (first k))) =
      evalDist (($ᵗ HMat) >>= fun H ↦ F (H.row (first k) + u)) := by
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross _
      (AddGroup.addRight_bijective (vecMulVec (Row.pivot (first k)) u))]
    refine evalDist_bind_congr' _ fun H ↦ ?_
    have h : (H + vecMulVec (Row.pivot (first k)) u : HMat).row (first k) =
        H.row (first k) + u := by
      funext j
      simp [row_apply, vecMulVec_apply, Row.pivot]
    rw [h]
  refine (evalDist_bind_congr' _ he).trans ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ HMat) (by simp)]
  exact evalDist_bind_congr' _ fun H ↦ evalDist_bind_bijective_uniform_cross _
    (AddGroup.addLeft_bijective (H.row (first k))) F

noncomputable def stage (j : ℕ) := do
  let X ← LearningWithErrors.distr (problem k)
  let y ← $ᵗ Y
  derived k O (X.1, X.2 + (2:ZMod Q)^(cutoff k + j) • y)

theorem stage_law (j : ℕ) :
    evalDist (draw O k (2^(cutoff k+j))) = evalDist (stage O k j) := by
  unfold draw stage
  exact evalDist_bind_congr' _ fun X ↦ uniform k
    (fun y ↦ derived k O (X.1, X.2 + (2:ZMod Q)^(cutoff k+j) • y))

local instance length_ne : NeZero (length k) := ⟨by unfold length scale; omega⟩

noncomputable def branch (b : Bool) := do
  let j ← $ᵗ Fin (length k)
  stage O k (j.val + if b then 1 else 0)

noncomputable def bitGap := (branch O k true).boolDistAdvantage (branch O k false)

theorem telescope (hk : 1 ≤ k) :
    (length k : ℝ) * bitGap O k = gap O k := by
  have hp : 0 < (length k : ℝ) := by unfold length scale; positivity
  have he : (2:ZMod Q)^(cutoff k + length k) = 0 := by
    have ht : 2 ≤ scale k := by unfold scale; omega
    unfold cutoff length
    rw [Nat.sub_add_cancel (by nlinarith : 2 * scale k ≤ scale k ^ 2)]
    have h := ZMod.natCast_self (modulus k)
    simpa [modulus] using h
  let f (j : ℕ) := Pr[= true | stage O k j].toReal
  have hs : bitGap O k = |𝔼 j : Fin (length k), (f (j.val+1) - f j.val)| := by
    unfold bitGap ProbComp.boolDistAdvantage branch
    rw [Projection.average, Projection.average, ← Finset.expect_sub_distrib]
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, f]
  rw [hs, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun j ↦ f (j+1) - f j), Finset.sum_range_sub, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  unfold f gap ProbComp.boolDistAdvantage
  rw [← probOutput_congr rfl (stage_law O k (length k)),
    ← probOutput_congr rfl (stage_law O k 0), he, add_zero]

theorem circular_iff_bit {P : Polynomial ℕ} (hl : HardAt samples) (hd : Small O P) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (bitGap O k)) := by
  rw [circular_iff_gap O hl hd]
  constructor
  · intro hg
    refine negligible_of_eventuallyLE ?_ hg
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hp : (1:ℝ) ≤ length j := by
      exact_mod_cast (show 1 ≤ length j by unfold length scale; omega)
    rw [← telescope O j hj]
    exact ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (show 0 ≤ bitGap O j from abs_nonneg _) hp)
  · intro hb
    let p : Polynomial ℕ := 2 * (Polynomial.X + 1)
    refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hb p)
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hp : p.eval j = length j := by simp [p, length, scale]
    rw [hp, ← telescope O j hj, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.External
