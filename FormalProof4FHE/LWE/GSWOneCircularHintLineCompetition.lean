import FormalProof4FHE.LWE.GSWOneCircularHintLineBenchmark

/-! # Comparison just with signed one-row competitors suffices -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Signed
open Recycle Tensor.Difference Retry Blocks
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product

variable (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, Proposal k (countAt k)) (K : ℕ → ℕ) (P : Polynomial ℕ)

def competes (k : ℕ) (c : VecAt k) (B : TailAt k) :=
  let A := prepend c B
  ∀ x y : Fin (countAt k) → Bool,
    objective (A,0) (H k A) (first k) (second k) (2^IntervalCover.levelAt k)
      (f k ∘ c) (K k) (narrowPrecision k) ≤
    2^(k*k) * Mixed.Normal.score (A,0) (data (first k) x y)
      (first k) (second k) (2^IntervalCover.levelAt k) (narrowPrecision k)

theorem pass {k : ℕ} (hs : 2^(k*k) * allowance k ≤ IntervalCover.precision k / 2)
    (c : VecAt k) (A : Recycle.Table (VecAt k) (countAt k)) (ha : coversAll A)
    (h : competes f H K k c (rows A)) : passesAtScore f H K k c (rows A) := by
  obtain ⟨x,y,hxy⟩ := ha (fun j ↦ if j = second k then
    ((2^IntervalCover.levelAt k : ℕ) : ZMod (modulus k)) else 0)
  refine (h x y).trans ((Nat.mul_le_mul_left _ (cheap_data A c (first k) (second k)
    (2^IntervalCover.levelAt k) (narrowPrecision k) x y hxy)).trans ?_)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hs

theorem comparison {k : ℕ} (hs : 2^(k*k) * allowance k ≤ IntervalCover.precision k / 2)
    (c : VecAt k) :
    Pr[competes f H K k c | $ᵗ TailAt k].toReal ≤
      Pr[passesAtScore f H K k c | $ᵗ TailAt k].toReal + ((2:ℝ)^k)⁻¹ := by
  classical
  let Bad := fun B ↦ competes f H K k c B ∧ ¬passesAtScore f H K k c B
  have hb := rare k Bad fun A ha h ↦ h.2 (pass f H K hs c A ha h.1)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← ENNReal.toReal_add probEvent_ne_top probEvent_ne_top]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨probEvent_ne_top,probEvent_ne_top⟩)
  refine le_trans ?_ (probEvent_or_le ($ᵗ TailAt k) (passesAtScore f H K k c) Bad)
  apply probEvent_mono''
  intro A h
  exact or_iff_not_imp_left.mpr (fun hn ↦ ⟨h,hn⟩)

def poor (k : ℕ) (c : VecAt k) :=
  ((P.eval k:ℕ):ℝ) * Pr[competes f H K k c | $ᵗ TailAt k].toReal < 2

theorem circular_of_competition (S : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hs : ∀ᶠ k in Filter.atTop, K k ≤ S.eval k)
    (hp : ∀ᶠ k in Filter.atTop, (dimension k : ℝ)^2 *
      Pr[poor f H K P k | $ᵗ VecAt k].toReal ≤ 1/2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := size countAt P) (I := Grid (budget countAt K))
        (Line.family (baseAt f (readMasks (search f H K)) (budget countAt K) P)
          (slopeAt f (readMasks (search f H K)) (budget countAt K) P) (budget countAt K))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  apply circular_of_score f H K P countPoly S D
    (Filter.Eventually.of_forall fun k ↦ (count_eval k).ge) hs _ hz hc
  filter_upwards [hp,slack,eventually_polynomial_lt P] with k h ht hu
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono probEvent_ne_top ?_)
    (sq_nonneg _)) h
  apply probEvent_mono''
  intro c hb
  have hsmall : ((P.eval k:ℕ):ℝ) * ((2:ℝ)^k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hu.le
  have hh := mul_le_mul_of_nonneg_left (comparison f H K ht c)
    (Nat.cast_nonneg (α := ℝ) (P.eval k))
  unfold poorScore at hb
  unfold poor
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Signed
