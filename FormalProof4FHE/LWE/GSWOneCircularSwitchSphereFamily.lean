import FormalProof4FHE.LWE.GSWOneCircularSwitchSphere

/-! # Binary LWE bounds on Hamming spheres of offsets for the genuine stored-key response -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Sphere
open Restriction Prediction Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)

theorem uniform (hl : Hard cubic) (hd : Small D P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k j, 4 ≤ min j (dimension k-j) → cubic k ≤ 2*min j (dimension k-j) →
        ∀ c, average (fun x ↦ |profile D k (Parity.combine c x)|) j ≤ b k := by
  obtain ⟨b,hb,h⟩ := direct D hl hd
  refine ⟨fun k ↦ (dimension k : ℝ) * b k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb Flip.Original.size)
    intro k
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Flip.Original.size_eq]
  intro k j hj hc c
  have hs : smallOn (cubic k) (b k) (profile D k) := by
    intro e a
    refine le_trans (Finset.expect_le_expect fun x _ ↦ ?_) (h k e a)
    exact (Finset.abs_expect_le _ _).trans (le_abs_self _)
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hs (Prefix.splitAt (Block.fits k)) Parity.emptyBits)
  exact (middle hs c hj hc).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) hb0)

def radius (k : ℕ) := (cubic k + 1)/2

theorem fits (k : ℕ) (hk : 1 ≤ k) :
    4 ≤ min (radius k) (dimension k-radius k) ∧
    cubic k ≤ 2*min (radius k) (dimension k-radius k) := by
  have hn : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension,scale]
  have h1 : 8 ≤ (k+1)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ k+1) 3
  have h2 : (k+1)^3 ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold radius cubic
  omega

noncomputable def prefixGap (k J : ℕ) :=
  |∑ j ∈ Finset.range J, (average (profile D k) j - average (profile D k) (j+1))|

theorem distance_at (k J : ℕ) :
    |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - prefixGap D k J| ≤
      average (fun x ↦ |profile D k x|) J := by
  have hz : average (profile D k) 0 = profile D k Parity.emptyBits := by
    simp [average,Interaction.mean,Interaction.layer]
    apply congrArg (profile D k)
    funext i
    simp [indicator,Parity.emptyBits]
  unfold prefixGap
  rw [Finset.sum_range_sub',hz,fresh,Reindexed.original]
  change abs (|profile D k Parity.emptyBits| - _) ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  unfold average Interaction.mean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg ((dimension k).choose J) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

noncomputable def path (k : ℕ) := prefixGap D k (radius k)

theorem distance (k : ℕ) :
    |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - path D k| ≤
      average (fun x ↦ |profile D k x|) (radius k) :=
  distance_at D k (radius k)

theorem circular_iff_path (hl : Hard cubic) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (path D k)) := by
  obtain ⟨b,hb,h⟩ := uniform D hl hd
  have he (k : ℕ) (hk : 1 ≤ k) :
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - path D k| ≤ b k := by
    refine (distance D k).trans ?_
    have hz (x : Bits (dimension k)) : Parity.combine Parity.emptyBits x = x := by
      funext i
      simp [Parity.combine,Parity.emptyBits]
    simpa only [hz] using h k _ (fits k hk).1 (fits k hk).2 Parity.emptyBits
  constructor <;> intro hh <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh hb) <;>
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  all_goals
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (he k hk)).1,(abs_le.mp (he k hk)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Sphere
