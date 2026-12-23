import FormalProof4FHE.LWE.GSWOneCircularTriangleLoss
import FormalProof4FHE.LWE.GSWOneCircularHybridFamily

/-! # Equivalence with the derived test on a triangular quadratic table -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

noncomputable def tableGap (k : ℕ) :=
  gap (cutoff k) (native k) (publicSamples k) (narrow k) (wideRadius k) (retries k) (D k)

theorem negligible_difference
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal |SingleScale.fullGap D k - tableGap D k|) := by
  have hv := hash_negligible (fun k ↦ Fintype.card (Vec (modulus k) (dimension k))) (by
    intro k
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hc := hash_negligible (fun k ↦ Fintype.card (Col (modulus k) (dimension k))) (by
    intro k
    simp only [Col, Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, pow_succ, le_refl])
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add flood_negligible hv) (negligible_ofReal_add hc hw))
  filter_upwards [Filter.eventually_ge_atTop 7] with k hk
  exact ENNReal.ofReal_le_ofReal (comparison (cutoff k) (native k) (publicSamples k)
    (narrow k) (wideRadius k) (retries k) (D k) (tolerance k) (narrowPrecision k)
    rfl (Product.scale_bound k (by omega)) (narrow_support_bound k)
    (SingleScale.tolerance_bound k hk))

theorem circular_iff_table
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (tableGap D k)) := by
  have h := negligible_difference D hz
  change negligible (fun k ↦ ENNReal.ofReal (SingleScale.fullGap D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (SingleScale.fullGap D k - tableGap D k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (SingleScale.fullGap D k - tableGap D k)])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle
