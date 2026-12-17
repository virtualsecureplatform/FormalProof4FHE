import FormalProof4FHE.LWE.GSWOneCircularHintProject

/-! # A shared adaptive projection for the full fresh GSW view -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Equation (Input substitute)

abbrev Index (k : ℕ) := Ticket (dimension k) (narrowPrecision k)

noncomputable def penalty : Polynomial ℕ :=
  let t := Polynomial.X + 1
  (2 * (2 * t^5 + 2) + 1) * (2 * (2 * t^5 + 1 + t^4) + 1)

theorem penalty_eval (k : ℕ) : penalty.eval k = Fintype.card (Index k) := by
  unfold Index Ticket
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp [penalty, narrowPrecision, dimension,
    RecursiveFeatureBootstrapParameters.dimension, RecursiveFeaturePublicKeyParameters.dimension,
    binaryDimension, scale]

variable {r : ℕ → ℕ} (d : ℕ)
  (L : ∀ k, Input k (r k) → Projection (modulus k) (r k))
  (H : ∀ k, ℤ → Input k (r k) → Fin (dimension k) → Fin (dimension k) →
    Equation.Certificate (dimension k) (r k))

def build (k : ℕ) (p : Index k) : Builder (modulus k) (dimension k) (r k) :=
  fun X i j ↦
    let z := guess X (L k X) (narrowPrecision k) p
    let C := H k z X i j
    Gram.output X (substitute C z) (remainder X (L k X) C i j (2^levelAt k))

def family (k : ℕ) (p : Index k) : Plan k (r k) :=
  compiler (native k) (publicSamples k) (levelAt k) (build L H k p)

def succeeds (k : ℕ) (x : (Fin (dimension k) → Bool) × Input k (r k)) :=
  let z := exactSum x.1 x.2 (L k x.2)
  ∀ i j, i ≠ j →
    let C := H k z x.2 i j
    Gram.Valid (substitute C z) (remainder x.2 (L k x.2) C i j (2^levelAt k))
      (modulus k) d (narrowPrecision k) (precision k)

noncomputable def chance (k : ℕ) :=
  Pr[succeeds d L H k | Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

theorem success_le (k : ℕ) (hk : Ready k) :
    chance d L H k ≤ mass (r := r) (I := Index) (family L H) k := by
  let S := tapes (narrow k) (dimension k) (r k) (count k)
  let B := fun p ↦ miss (native k) (publicSamples k) (levelAt k) (build L H k p) (precision k)
  have hu : Pr[fun t ↦ ∃ p, ¬ B p t | S].toReal ≤ mass (r := r) (I := Index) (family L H) k := by
    refine (Hint.union S B).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    exact sub_le_sub_left (ENNReal.toReal_mono probEvent_ne_top
      (failure_le (native k) (publicSamples k) (levelAt k) (build L H k p) (precision k)
        (narrowPrecision k) rfl (stretch hk) (narrow k) (narrow_support_bound k))) _
  have hh := probEvent_congr' (p := succeeds d L H k) (q := succeeds d L H k) (fun _ _ ↦ Iff.rfl)
    (Pair.project_law (Equiv.refl (Fin (dimension k))) (narrow k) (r k) (count k))
  rw [probEvent_map] at hh
  unfold chance
  rw [← hh]
  refine le_trans (ENNReal.toReal_mono probEvent_ne_top ?_) hu
  apply probEvent_mono
  intro t ht hs
  change succeeds d L H k (t.1,t.2.1) at hs
  have he (a : Fin (r k)) : (Carry.error t.1 t.2.1 a).natAbs ≤ narrowPrecision k := by
    simp only [tapes, aux, bind_assoc, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨s, _, A, _, e, he, f, _, rfl⟩ := ht
    simp only [Carry.error, Pi.add_apply, add_sub_cancel_left]
    exact narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he a)
  obtain ⟨b,hb⟩ := present t.1 t.2.1 (L k t.2.1) (narrowPrecision k) he
  refine ⟨b, ?_⟩
  rintro ⟨i,j,hij,hf⟩
  have hc := Gram.correct t.1 t.2.1 _ _ i j (2^levelAt k) d _ (precision k) he
    (substitute_form t.1 t.2.1 (L k t.2.1)
      (H k (exactSum t.1 t.2.1 (L k t.2.1)) t.2.1 i j) i j _) (hs i j hij)
  apply Nat.not_lt_of_ge hc
  simpa only [build, hb, Nat.cast_pow, Nat.cast_ofNat] using hf

theorem circular_of_projection (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * chance d L H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Index) (family L H) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  refine Hint.circular (r := r) (I := Index) (family L H) (penalty*P) D ?_ hz hc
  filter_upwards [hp, eventually_ready] with k hk ht
  have hs := hk.trans (mul_le_mul_of_nonneg_left (success_le d L H k ht) (Nat.cast_nonneg _))
  rw [Polynomial.eval_mul, penalty_eval, Nat.cast_mul, mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hs

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
