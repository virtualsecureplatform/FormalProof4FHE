import FormalProof4FHE.LWE.GSWOneCircularHintRetry

/-! # Trying independent blocks with the same proposed integer sum -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Equation (Input)

variable {r : ℕ → ℕ} (F : ∀ k, ℤ → Algorithm k (r k + 1))
  (A : ∀ k, ℤ → Input k (r k + 1) → Prop) [∀ k z, DecidablePred (A k z)]

def pass (k : ℕ) (x : Draw (modulus k) (dimension k) (r k + 1)) :=
  A k (Fraction.lin x.1 x.2 0) x.2

def Sound : Prop :=
  ∀ k s X, (∀ a, (Carry.error s X a).natAbs ≤ narrowPrecision k) →
    pass A k (s,X) →
    ¬Pair.fails (first k) (second k) (F k (Fraction.lin s X 0))
      (IntervalCover.levelAt k) (IntervalCover.precision k) (s,X)

def trials (P : Polynomial ℕ) (k : ℕ) := (2 * dimension k)^2 * P.eval k

abbrev size (r : ℕ → ℕ) (P : Polynomial ℕ) (k : ℕ) := trials P k * r k + 1

def accepted (P : Polynomial ℕ) (k : ℕ) (z : ℤ) (X : Input k (size r P k)) :=
  Finset.univ.filter fun b : Fin (trials P k) ↦ A k z (slice X b)

def solve (P : Polynomial ℕ) (k : ℕ) (z : ℤ) : Algorithm k (size r P k) := fun X ↦
  if h : (accepted A P k z X).Nonempty then
    F k z (slice X ((accepted A P k z X).min' h))
  else 0

theorem select_sound (hs : Sound F A) (P : Polynomial ℕ) (k : ℕ)
    (x : Draw (modulus k) (dimension k) (size r P k))
    (hx : ∀ a, (Carry.error x.1 x.2 a).natAbs ≤ narrowPrecision k)
    (hf : Hint.fail 0 (solve F A P k) (first k) (second k)
      (IntervalCover.levelAt k) (IntervalCover.precision k) x) :
    nonePass (pass A k) (trials P k) x := by
  intro b hb
  let z := Fraction.lin x.1 x.2 0
  let J := accepted A P k z x.2
  have hn : J.Nonempty := by
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [pass, lin_slice] using hb
  let c := J.min' hn
  let Y := slice (r := r k) x.2 c
  have hp : pass A k (x.1,Y) := by
    have h : A k z Y := (Finset.mem_filter.mp (J.min'_mem hn)).2
    simpa only [pass, Y, lin_slice, z] using h
  have he (a : Fin (r k + 1)) : (Carry.error x.1 Y a).natAbs ≤ narrowPrecision k := by
    rw [show Y = slice x.2 c from rfl, error_slice]
    exact hx _
  have heq : solve F A P k z x.2 = F k z Y := by
    rw [solve, dite_eq_left hn]
  apply hs k x.1 Y he hp
  change Pair.fails _ _ (solve F A P k z) _ _ x at hf
  unfold Pair.fails at hf ⊢
  rw [heq] at hf
  simpa only [Y, lin_slice, z] using hf

theorem failure_le (hs : Sound F A) (P : Polynomial ℕ) (k : ℕ) :
    failure (r := size r P) (fun _ ↦ 0) (solve F A P) k ≤
      Pr[nonePass (pass A k) (trials P k) |
        Pair.instanceDraw (dimension k) (size r P k) (narrow k)].toReal := by
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro x hx hf
  exact select_sound F A hs P k x (Carry.error_bound (rows := size r P) k x hx) hf

def Rare (P : Polynomial ℕ) : Prop :=
  ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 *
    Pr[poor (narrow k) (pass A k) (P.eval k) | seed (dimension k) (narrow k)].toReal ≤ 1/4

theorem circular_of_trials (hs : Sound F A) (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : Rare A P)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (gap (r := size r P) (I := Hint.Index)
      (plans (r := size r P) (fun _ ↦ 0) (solve F A P)) (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  refine circular_of_equation (r := size r P) (fun _ ↦ 0) (solve F A P) D ?_ hz hc
  filter_upwards [hp] with k hk
  exact (mul_le_mul_of_nonneg_left (failure_le F A hs P k) (sq_nonneg _)).trans
    (threshold (narrow k) (pass A k) (P.eval k) (by have := dimension_ge k; omega) hk)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
