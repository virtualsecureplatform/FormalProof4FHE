import FormalProof4FHE.LWE.GSWOneCircularHintLineRetryFamily

/-! # The conditional search problem uses only uniform masks -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Blocks Recycle

abbrev VecAt (k : ℕ) := Vec (modulus k) (dimension k)

theorem tail_law (k r : ℕ) :
    evalDist ((fun A ↦ (Blocks.emit (fun _ ↦ false) A).1) <$>
      ProbComp.sampleIID r (column (dimension k) (narrow k))) =
      evalDist ($ᵗ Fraction.Masks k r) := by
  refine Eq.trans ?_ (Fraction.masks_uniform k r)
  have h := evalDist_map_eq_of_evalDist_eq
    (draw_law (n := dimension k) (r := r) (narrow k)) (fun x ↦ x.2.1)
  rw [h]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Blocks.emit]
  exact (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _).symm

theorem head_law (k : ℕ) :
    evalDist ((fun x ↦ x.2.1) <$> seed (dimension k) (narrow k)) =
      evalDist ($ᵗ VecAt k) := by
  simp only [seed, column, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]
  conv_rhs => rw [← bind_pure ($ᵗ VecAt k)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

def prepend {k r : ℕ} (a : VecAt k) (B : Fraction.Masks k r) : Fraction.Masks k (r+1) :=
  Matrix.of fun i ↦ Fin.cons (a i) (B i)

theorem prepend_eq {k r : ℕ} (x : Seed (modulus k) (dimension k))
    (Y : Tail (modulus k) (dimension k) r) :
    prepend x.2.1 (Blocks.emit (fun _ ↦ false) Y).1 = (small x Y).1 := by
  ext i j
  cases j using Fin.cases <;> simp [prepend,small,Blocks.emit]

abbrev MaskSearch (k r : ℕ) := Fraction.Masks k (r+1) →
  Mixed.Witness (dimension k) (r+1) × (Fin (r+1) → ℤ)

variable {r : ℕ → ℕ} (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, MaskSearch k (r k)) (L : ℕ → ℕ) (P : Polynomial ℕ)

def readMasks (k : ℕ) : Search k (r k) := fun X ↦ H k X.1

def accepts (k : ℕ) (i j : Fin (dimension k)) (a : VecAt k) (B : Fraction.Masks k (r k)) :=
  check f (readMasks H) L k (Pair.act (Pair.move (first k) (second k) i j) (prepend a B,0))

def good (k : ℕ) (a : VecAt k) :=
  ∀ i j, i ≠ j → 1 ≤ ((P.eval k:ℕ):ℝ) *
    Pr[accepts f H L k i j a | $ᵗ Fraction.Masks k (r k)].toReal

theorem rich_iff (k : ℕ) (x : Seed (modulus k) (dimension k)) :
    rich (narrow k) (passesAt f (readMasks H) L k) (first k) (second k) (P.eval k) x ↔
      good f H L P k x.2.1 := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  have h := probEvent_congr' (p := accepts f H L k i j x.2.1)
    (q := accepts f H L k i j x.2.1) (fun _ _ ↦ Iff.rfl) (tail_law k (r k))
  rw [probEvent_map] at h
  rw [poor,not_lt,← h]
  simp only [accepts, prepend_eq]
  rfl

theorem favorable_eq (k : ℕ) :
    favorable f (readMasks H) L P k = Pr[good f H L P k | $ᵗ VecAt k].toReal := by
  have h := probEvent_congr' (p := good f H L P k) (q := good f H L P k)
    (fun _ _ ↦ Iff.rfl) (head_law k)
  rw [probEvent_map] at h
  rw [favorable,← h]
  simp only [show rich (narrow k) (passesAt f (readMasks H) L k) (first k) (second k)
    (P.eval k) = (fun x ↦ good f H L P k x.2.1) from
      funext fun x ↦ propext (rich_iff f H L P k x)]

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
