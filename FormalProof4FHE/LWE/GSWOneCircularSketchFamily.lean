import FormalProof4FHE.LWE.GSWOneCircularSketchGame
import FormalProof4FHE.LWE.GSWOneCircularSecurity

/-! # Additive body observations at the reusable GSW dimensions -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem range_bound {q n p : ℕ} [NeZero q] {G : Type} [AddCommGroup G] [Fintype G]
    (g : GSWGadget.Parameters q) (χ : ProbComp (ZMod q)) (D : Observer g n p)
    (L : Vec q (errorCount g n p) →+ G)
    (K : Mask q n (errorCount g n p) → G → ProbComp Bool)
    (hd : reads g p D L K) :
    advantage g n p χ D ≤ Real.sqrt (Fintype.card G / (2:ℝ)^n) := by
  classical
  let : Fintype L.range := Fintype.ofFinite _
  let : SampleableType L.range := SampleableType.ofFintype _
  have hs : Function.Surjective L.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  refine (advantage_le g p χ D L.rangeRestrict (fun A y ↦ K A y.val) hs hd).trans ?_
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)) (by positivity))

theorem margin (k r : ℕ) (hr : r ≤ scale k ^ 3) :
    Real.sqrt ((modulus k:ℝ)^r / (2:ℝ)^dimension k) ≤ (1/2:ℝ)^k := by
  have hd : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have hs : scale k ^ 2 * r + k * 2 ≤ dimension k := by
    have h := Nat.mul_le_mul_left (scale k ^ 2) hr
    rw [← pow_add] at h
    rw [hd]
    have h2 : 2*k ≤ scale k ^ 5 := by
      refine le_trans ?_ (Nat.pow_le_pow_right (show 0 < scale k by unfold scale; omega)
        (by decide : 2 ≤ 5))
      unfold scale
      nlinarith
    norm_num at h
    omega
  unfold modulus
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  refine le_trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (show (2:ℝ)^(scale k ^ 2 * r + k * 2) ≤ 2^dimension k from
      pow_le_pow_right₀ (by norm_num) hs))) ?_
  rw [pow_add, pow_mul (2:ℝ) k 2, ← div_div, div_self (by positivity),
    Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by positivity),
    div_pow, one_pow]

variable {r : ℕ → ℕ} (χ : ∀ k, ProbComp (ZMod (modulus k))) (D : ∀ k, ViewObserver k)
    (L : ∀ k, Vec (modulus k) (count k) →+ Vec (modulus k) (r k))
    (K : ∀ k, Mask (modulus k) (dimension k) (count k) → Vec (modulus k) (r k) → ProbComp Bool)

theorem circular (hr : ∀ᶠ k in Filter.atTop, r k ≤ scale k ^ 3)
    (hd : ∀ᶠ k in Filter.atTop, reads (native k) (publicSamples k) (D k) (L k) (K k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (χ k) (D k))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hr,hd] with k hk he
  apply ENNReal.ofReal_le_ofReal
  refine (range_bound (native k) (χ k) (D k) (L k) (K k) he).trans ?_
  simpa only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] using
    margin k (r k) hk

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
