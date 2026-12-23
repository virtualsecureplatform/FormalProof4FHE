import FormalProof4FHE.LWE.GSWOneCircularHintCoverage
import FormalProof4FHE.LWE.GSWOneCircularHintGramTrials

/-! # From conditional pair coverage to one test on a full fresh key -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Equation (Input)
open Pair

variable {r : ℕ → ℕ} (F : ∀ k, ℤ → Algorithm k (r k + 1))
  (A : ∀ k, ℤ → Input k (r k + 1) → Prop) [∀ k z, DecidablePred (A k z)]
  (P : Polynomial ℕ)

def common (k : ℕ) :=
  rich (narrow k) (pass A k) (first k) (second k) (P.eval k)

def family := plans (r := size r P) (fun _ ↦ 0) (solve F A P)

theorem common_mass (hs : Sound F A) (k : ℕ) (hk : IntervalCover.Ready k) :
    Pr[common A P k | seed (dimension k) (narrow k)].toReal ≤
      2 * mass (r := size r P) (I := Hint.Index) (family F A P) k := by
  let U := fun b : Hint.Index k ↦ expand (first k) (second k)
    (run 0 (narrowPrecision k) (solve F A P k) b)
  let B := fun b ↦ miss (native k) (publicSamples k) (IntervalCover.levelAt k)
    (U b) (IntervalCover.precision k)
  let S := tapes (narrow k) (dimension k) (size r P k) (count k)
  have hu : Pr[fun t ↦ ∃ b, ¬ B b t | S].toReal ≤
      mass (r := size r P) (I := Hint.Index) (family F A P) k := by
    refine (Hint.union S B).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    exact sub_le_sub_left (ENNReal.toReal_mono probEvent_ne_top
      (Product.failure_le (native k) (publicSamples k) (IntervalCover.levelAt k) (U b)
        (IntervalCover.precision k) (narrowPrecision k) rfl (IntervalCover.stretch hk)
        (narrow k) (narrow_support_bound k))) _
  let G := covered (pass A k) (first k) (second k) (trials P k)
  have hh := probEvent_congr' (p := G) (q := G) (fun _ _ ↦ Iff.rfl)
    (project_law (Equiv.refl (Fin (dimension k))) (narrow k) (size r P k) (count k))
  rw [probEvent_map] at hh
  refine (coverage (narrow k) (pass A k) (first k) (second k) (P.eval k)
    (by have := dimension_ge k; omega)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change Pr[G | instanceDraw (dimension k) (size r P k) (narrow k)].toReal ≤ _
  rw [← hh]
  refine le_trans (ENNReal.toReal_mono probEvent_ne_top ?_) hu
  apply probEvent_mono
  intro t ht hg
  change G (t.1,t.2.1) at hg
  obtain ⟨b,hb⟩ := present 0 (narrowPrecision k) (narrow k) (narrow_support_bound k) t ht
  refine ⟨b, ?_⟩
  rintro ⟨i,j,hij,hf⟩
  let σ := move (first k) (second k) i j
  have he (a : Fin (size r P k)) :
      (Carry.error (t.1 ∘ σ) (act σ t.2.1) a).natAbs ≤ narrowPrecision k := by
    simp only [Carry.error, act, mask_eq]
    simp only [tapes, aux, bind_assoc, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨s, _, M, _, e, he, f, _, rfl⟩ := ht
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he a)
  apply hg i j hij
  apply select_sound F A hs P k (t.1 ∘ σ, act σ t.2.1) he
  obtain ⟨hi,hj⟩ := move_apply _ _ i j (distinct k) hij
  simp only [Hint.fail, Pair.fails, U, expand, pull_value, run, lin_act, σ,
    show ∀ τ, guess 0 (narrowPrecision k) b (act τ t.2.1) =
      Fraction.lin t.1 t.2.1 0 from fun _ ↦ hb, GSWSelfKey.binaryEmbed,
    Function.comp_apply, hi, hj] at hf ⊢
  exact hf

theorem circular_of_common (hs : Sound F A) (Q : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((Q.eval k:ℕ):ℝ) *
      Pr[common A P k | seed (dimension k) (narrow k)].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (gap (r := size r P) (I := Hint.Index)
      (family F A P) (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  refine Hint.circular (r := size r P) (I := Hint.Index) (family F A P) (penalty*Q) D ?_ hz hc
  filter_upwards [hp, IntervalCover.eventually_ready] with k h hk
  have hb := h.trans (mul_le_mul_of_nonneg_left (common_mass F A P hs k hk) (Nat.cast_nonneg _))
  rw [Polynomial.eval_mul, penalty_eval, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card (Hint.Index k)))]

theorem circular_of_common_gram (d : ℕ) (H : ∀ k, Search k (r k))
    (Q : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((Q.eval k:ℕ):ℝ) *
      Pr[common (r := r) (test d H) P k | seed (dimension k) (narrow k)].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (gap (r := size r P) (I := Hint.Index)
      (family (r := r) (attempt H) (test d H) P) (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) :=
  circular_of_common (r := r) (attempt H) (test d H) P (sound d H) Q D hp hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
