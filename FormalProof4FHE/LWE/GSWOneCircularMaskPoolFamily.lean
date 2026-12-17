import FormalProof4FHE.LWE.GSWOneCircularMaskPool
import FormalProof4FHE.LWE.GSWOneCircularOrbitFamily

/-! # The mixed residual after a polynomial-loss sequence of block simulations -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
open Restriction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
  Tangent.Clique

variable {d : ℕ → ℕ}
  (f : ∀ k, LayoutAt (d k) (dimension k))
  (l : ∀ k, List (LayoutAt (d k) (dimension k)))
  (D : ∀ k, ViewObserver k)

def trial (k : ℕ) :=
  pooled (native k) (publicSamples k) (Orbit.levels k) (f k) (l k) (D k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (trial f l D k))

def mixed (k : ℕ) := rest (native k) (publicSamples k) (Orbit.levels k) (l k) (D k)

theorem circular_iff (P : Polynomial ℕ) (hp : ∀ k, 4 * 2^(l k).length ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost f l D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |2^(l k).length * remaining f (mixed l D) k|) := by
  have hw := Restriction.wide_negligible (r := d) (trial f l D) hc
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  rw [remaining, ← identity, mixed, exact_gap, abs_mul, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ 4 * 2^(l k).length), ENNReal.ofReal_mul (by positivity),
    advantage_eq_boolDistAdvantage]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast hp k

theorem of_pairs (P : Polynomial ℕ) (hp : ∀ k, 4 * 2^(l k).length ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost f l D k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (∑ u, PairRank.term f (mixed l D) k u))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff f l D P hp hc]
  refine negligible_of_le ?_ (negligible_polynomial_mul ht P)
  intro k
  rw [remaining, ← identity, abs_mul, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ 2^(l k).length), ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ (ENNReal.ofReal_le_ofReal
    (PairRank.bound (f k) (native k) (publicSamples k) (fresh k) (mixed l D k)))
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have h := hp k
  exact_mod_cast (show 2^(l k).length ≤ P.eval k by omega)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
