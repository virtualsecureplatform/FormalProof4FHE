import FormalProof4FHE.LWE.GSWOneCircularStoredParityVolume

/-! # The reverse reduction on the original key, with no extra validation sample -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSampling Prediction GSWStoredSecurityView

theorem margin (k : ℕ) (hk : 2 ≤ k) :
    2^dimension k * (2*(wideRadius k:ℝ)+1)^count k / (modulus k:ℝ)^count k ≤ (1/2:ℝ)^k := by
  have hm : dimension k + k ≤ count k := by
    have h : dimension k + 1 ≤ growth k :=
      Nat.le_mul_of_pos_right _ (by unfold scale; positivity)
    unfold count errorCount publicSamples
    omega
  have hw : 2 * (2 * wideRadius k + 1) ≤ modulus k := by
    have hp : 0 < wideRadius k := by unfold wideRadius weight radius; positivity
    have h : 8 * wideRadius k ≤ modulus k := by
      rw [← radius_eq k (by omega)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 3 ≤ scale k by unfold scale; omega))
    omega
  have hq : 0 < modulus k := by unfold modulus; positivity
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_right_comm, ← pow_add]
  exact_mod_cast (Nat.mul_le_mul_right ((2 * wideRadius k + 1)^count k)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hw _)

abbrev Candidate (k : ℕ) :=
  StoredView (native k) (dimension k) (publicSamples k) → ProbComp (Bits (dimension k))

variable (S : ∀ k, Candidate k)

def verifier (k : ℕ) : ViewObserver k :=
  validate (native k) (publicSamples k) (wideRadius k) (S k)

theorem search_of_circular
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost (verifier S) k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (verifier S k)))) :
    negligible (fun k ↦ ENNReal.ofReal
      (success (fresh k) (native k) (publicSamples k) (S k))) := by
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (verifier S k)) hz
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hc hw)
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  exact ENNReal.ofReal_le_ofReal ((validation_bound (fresh k) (native k) (publicSamples k)
    (wideRadius k) (S k) (fresh_bound k)).trans (add_le_add le_rfl (margin k hk)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
