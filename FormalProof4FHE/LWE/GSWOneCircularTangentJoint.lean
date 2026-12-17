import FormalProof4FHE.LWE.GSWOneCircularTangentTwin
import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # One binary LWE challenge for the shared-vector and zero branches -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Joint
open Restriction Recycle Extrapolate GSWQuadraticPreimage Prediction GSWSelfKey

variable {q d m n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j
local notation "S" j:arg => LearningWithErrors.distr (binary d j χ)
local notation "U" j:arg => LearningWithErrors.uniformDistr (binary d j χ)

def run (K : Raw m → Raw n → ProbComp Bool) (X : Raw (m+n)) :=
  Function.uncurry K (splitEquiv (ZMod q) d m n X)

theorem real (K : Raw m → Raw n → ProbComp Bool) :
    evalDist (S (m+n) >>= run K) =
      evalDist (do
        let s ← $ᵗ Bits d
        let x ← Twin.fixed χ m s
        let y ← Twin.fixed χ n s
        K x y) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist d m n ($ᵗ (Bits d)) binaryEmbed χ)
    (fun x ↦ Function.uncurry K (TwoBlock.toTranscriptPair x))
  simp only [bind_assoc, pure_bind] at hs
  refine hs.trans ?_
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    bind_assoc, pure_bind, Twin.fixed]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem uniform (K : Raw m → Raw n → ProbComp Bool) :
    evalDist (U (m+n) >>= run K) =
      evalDist (do
        let x ← U m
        let y ← U n
        K x y) := by
  have hu (j : ℕ) : U j = ($ᵗ Raw j) :=
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _
  simp only [hu]
  let E := splitEquiv (ZMod q) d m n
  exact (evalDist_bind_bijective_uniform_cross E E.bijective (Function.uncurry K)).trans
    (Restriction.split_draw (Equiv.refl (Raw m × Raw n)) (Function.uncurry K)).symm

theorem fixed (A : Raw m → ProbComp Bool) :
    evalDist (S m >>= A) =
      evalDist (do
        let s ← $ᵗ Bits d
        Twin.fixed χ m s >>= A) := by
  simp [LearningWithErrors.distr, binary, embeddedBatchProblem, Twin.fixed, monad_norm]
  rw [evalDist_bind_bind_swap]

variable (A : BatchTranscript (ZMod q) d m → ProbComp Bool) (B : BatchTranscript (ZMod q) d n → ProbComp Bool)

theorem discard {α β : Type} (X : ProbComp α) (Y : α → ProbComp β)
    (T : α → ProbComp Bool) :
    evalDist (X >>= fun x ↦ Y x >>= fun _ ↦ T x) = evalDist (X >>= T) := by
  refine evalDist_bind_congr' _ fun x ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem left :
    delta (S (m+n)) (U (m+n)) (run fun x (_ : Raw n) ↦ A x) = delta (S m) (U m) A := by
  unfold delta score
  rw [probOutput_congr rfl (real χ _), probOutput_congr rfl (uniform χ _),
    probOutput_congr rfl (fixed χ A)]
  rw [probOutput_congr rfl (discard (U m) (fun _ ↦ U n) A)]
  have h : evalDist (do
      let s ← $ᵗ Bits d
      let x ← Twin.fixed χ m s
      let _ ← Twin.fixed χ n s
      A x) = evalDist (($ᵗ Bits d) >>= fun s ↦ Twin.fixed χ m s >>= A) := by
    refine evalDist_bind_congr' _ fun s ↦ ?_
    exact discard _ _ _
  rw [probOutput_congr rfl h]

theorem right :
    delta (S (m+n)) (U (m+n)) (run fun (_ : Raw m) y ↦ B y) = delta (S n) (U n) B := by
  unfold delta score
  rw [probOutput_congr rfl (real χ _), probOutput_congr rfl (uniform χ _),
    probOutput_congr rfl (fixed χ B)]
  rw [probOutput_congr rfl (discard ($ᵗ Bits d) (Twin.fixed χ m)
    (fun s ↦ Twin.fixed χ n s >>= B))]
  simp

def test := draw ![run (fun x (_ : Raw n) ↦ square (S m) (U m) A x),
  run (fun (_ : Raw m) y ↦ square (S n) (U n) B y)]

theorem exact_cost :
    4 * LearningWithErrors.realAdvantage (binary d (m+n) χ) (test χ A B) =
      (LearningWithErrors.realAdvantage (binary d m χ) A)^2 +
      (LearningWithErrors.realAdvantage (binary d n χ) B)^2 := by
  simp only [advantage_eq_boolDistAdvantage]
  change 4 * |delta (S (m+n)) (U (m+n)) (test χ A B)| =
    |delta (S m) (U m) A|^2 + |delta (S n) (U n) B|^2
  rw [test, delta_draw, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, left, right, square_delta, sq_abs]
  rw [abs_of_nonneg (by positivity)]
  ring

theorem decay (f : ℕ → ℝ) (h : negligible (fun k ↦ ENNReal.ofReal ((f k)^2))) :
    negligible (fun k ↦ ENNReal.ofReal (f k)) := by
  refine negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (le_abs_self (f k))) ?_
  apply SearchFiber.decay_of_square (fun k ↦ |f k|) (fun _ ↦ abs_nonneg _)
  simpa only [sq_abs] using h

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) := test (narrow k) (zeroReduction D k)
  (Tangent.test (cutoff k) (Slot.full k) (High.observer Slot.full D k) 0)

noncomputable def cost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (dimension k) (count k + (dimension k).choose 2) (narrow k)) (challenge D k)

theorem identity (k : ℕ) :
    4 * cost D k = (zeroCost D k)^2 + (scaleCost Slot.full D (fun _ ↦ 0) k)^2 :=
  exact_cost (narrow k) (zeroReduction D k)
    (Tangent.test (cutoff k) (Slot.full k) (High.observer Slot.full D k) 0)

theorem circular_iff
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (scaleGap Slot.full D (fun _ ↦ 0) k)) := by
  have hh := negligible_ofReal_add hc hc
  have h4 : negligible (fun k ↦ ENNReal.ofReal (4 * cost D k)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hh hh)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith
  apply circular_iff_full
  · apply decay
    refine negligible_of_le ?_ h4
    intro k
    rw [identity]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  · apply decay
    refine negligible_of_le ?_ h4
    intro k
    rw [identity]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Joint
