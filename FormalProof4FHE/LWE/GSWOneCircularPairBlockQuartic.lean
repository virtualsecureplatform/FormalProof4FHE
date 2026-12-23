import FormalProof4FHE.LWE.GSWOneCircularPairBlockRelative

/-! # A concrete quartic block with an explicit fixed-pair error budget -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block.Quartic
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters Security IntervalCover

def width (k : ℕ) := 2 * scale k ^ 4

theorem size (k : ℕ) : width k * scale k = dimension k := by
  simp [width, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, pow_succ, mul_assoc]

theorem fits (k : ℕ) : width k ≤ dimension k := by
  rw [← size]
  exact Nat.le_mul_of_pos_right _ (by unfold scale; omega)

def layout (k : ℕ) : Fin (width k) ⊕ Fin (dimension k - width k) ≃ Fin (dimension k) :=
  Prefix.splitAt (fits k)

theorem two (k : ℕ) : 2 ≤ width k := Nat.le_mul_of_pos_right _ (by unfold scale; positivity)

def left (k : ℕ) : Fin (width k) := ⟨0, by have := two k; omega⟩
def right (k : ℕ) : Fin (width k) := ⟨1, two k⟩

theorem count_bound (k : ℕ) :
    2 * (((width k).choose 2 : ℝ) + layers k) ≤ 6 * (scale k : ℝ)^8 := by
  have hn : (width k).choose 2 ≤ 2 * scale k ^ 8 := by
    rw [Nat.choose_two_right]
    have hh := Nat.mul_le_mul_left (width k) (Nat.sub_le (width k) 1)
    have he : width k * width k = 4 * scale k ^ 8 := by unfold width; ring
    omega
  have hl : layers k ≤ scale k ^ 8 :=
    (Nat.log_le_self 2 (k+1)).trans (Nat.le_self_pow (by decide) _)
  exact_mod_cast (show 2 * ((width k).choose 2 + layers k) ≤ 6 * scale k ^ 8 by omega)

variable {r : ℕ → ℕ} (S : ∀ k, Solver (modulus k) (width k) (r k)) (D : ∀ k, ViewObserver k)

theorem native_bound
    (hp : ∀ᶠ k in Filter.atTop, 6 * (scale k : ℝ)^8 * failure left right S k ≤ layers k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (cost left right S layout (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine Block.logarithmic left right S layout D
    (Filter.Eventually.of_forall fun _ h ↦ Nat.zero_ne_one (congrArg Fin.val h)) ?_ hz hc
  filter_upwards [hp] with k hk
  exact (mul_le_mul_of_nonneg_right (count_bound k) ENNReal.toReal_nonneg).trans hk

theorem relative_bound
    (hp : ∀ᶠ k in Filter.atTop, 6 * (scale k : ℝ)^8 * Relative.miss left right S k ≤ layers k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Relative.budget left right S layout (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Relative.logarithmic left right S layout D
    (Filter.Eventually.of_forall fun _ h ↦ Nat.zero_ne_one (congrArg Fin.val h)) ?_ hz hc
  filter_upwards [hp] with k hk
  exact (mul_le_mul_of_nonneg_right (count_bound k) ENNReal.toReal_nonneg).trans hk

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block.Quartic
