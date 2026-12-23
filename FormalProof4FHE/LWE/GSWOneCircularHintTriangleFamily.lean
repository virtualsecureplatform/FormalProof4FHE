import FormalProof4FHE.LWE.GSWOneCircularHintTriangleCertificate

/-! # A joint reduction requiring only the existence of good multipliers -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Equation (Input)
open Mixed.Normal (Data raw)

variable {r : ℕ → ℕ}
  (L : ∀ k, Input k (r k) → Projection (modulus k) (r k))
  (A : ∀ k, Input k (r k) → Option (Triangle (dimension k)))
  (D : ∀ k, ℤ → Input k (r k) → Fin (dimension k) → Fin (dimension k) →
    Data (dimension k) (r k))

def search (k : ℕ) (z : ℤ) (X : Input k (r k)) (i j : Fin (dimension k)) :=
  match A k X with
  | some t => construct X (vector X (L k X)) (D k z X i j) i j (2^levelAt k) t
  | none => (⟨Mixed.Normal.finish X (D k z X i j) i j (2^levelAt k), 0⟩ :
      Equation.Certificate (dimension k) (r k))

def feasible (k : ℕ) (x : (Fin (dimension k) → Bool) × Input k (r k)) :=
  let v := vector x.2 (L k x.2)
  let z := exactSum x.1 x.2 (L k x.2)
  ∃ t V, A k x.2 = some t ∧ anchors v t ∧ (∀ i, (v i).natAbs ≤ V) ∧
    ∀ i j, i ≠ j → ∃ B,
      Fits (raw x.2 (D k z x.2 i j) i j (2^levelAt k)) v (modulus k) B ∧
      Budget (D k z x.2 i j) (modulus k) (narrowPrecision k) (precision k) V B

noncomputable def fitChance (k : ℕ) :=
  Pr[feasible L A D k | Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

theorem fitChance_le (d k : ℕ) :
    fitChance L A D k ≤ chance d L (search L A D) k := by
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  rintro x _ ⟨t,V,ht,h,hv,hs⟩ i j hij
  obtain ⟨B,hf,hb⟩ := hs i j hij
  simp only [search, ht]
  exact valid x.2 (vector x.2 (L k x.2)) _ i j _ t h hv hf _ d _ _ hb

theorem circular_of_fits (P : Polynomial ℕ) (O : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * fitChance L A D k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap O k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := r) (I := Index) (family L (search L A D)) (candidate O j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (O k))) := by
  refine circular_of_projection 0 L (search L A D) P O ?_ hz hc
  filter_upwards [hp] with k hk
  exact hk.trans (mul_le_mul_of_nonneg_left (fitChance_le L A D 0 k) (Nat.cast_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
