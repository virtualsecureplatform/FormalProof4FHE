import FormalProof4FHE.LWE.GSWOneCircularSuffix

/-! # Only the initial d prediction steps remain under d-dimensional LWE -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Prefix
open Prediction Security GSWSampling RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n r : ℕ} [NeZero q] [NeZero r] (hr : r ≤ n) (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)

def predictFirst : ProbComp Bool := do
  let i ← $ᵗ Fin r
  success χ g p D (Fin.castLE hr i)

noncomputable def firstBias := |(Pr[= true | predictFirst hr χ g p D]).toReal - 1/2|

theorem mean_eq : remaining hr χ g p D = r * firstBias hr χ g p D := by
  unfold remaining firstBias predictFirst
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.card_fin,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, mul_div_cancel₀ _ hn.ne']

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (A : ∀ k, ViewObserver k)

noncomputable def narrowCost (T : ∀ k, Test (modulus k) (d k) (count k)) (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (T k))

theorem twice_negligible (T : ∀ k, Test (modulus k) (d k) (count k))
    (ht : negligible (fun k ↦ ENNReal.ofReal (narrowCost T k))) :
    negligible (fun k ↦ ENNReal.ofReal (2 * LearningWithErrors.realAdvantage
      (binary (d k) (count k) (fresh k)) (T k))) := by
  have hb := Restriction.wide_negligible (r := d) T ht
  simpa only [two_mul] using negligible_ofReal_add hb hb

def stepReduction (i : ∀ k, Fin (dimension k)) (k : ℕ) :=
  stepTest (h k) (native k) (publicSamples k) (A k) (i k)

theorem later_negligible (i : ∀ k, Fin (dimension k)) (hi : ∀ k, d k ≤ (i k).val)
    (ht : negligible (fun k ↦ ENNReal.ofReal (narrowCost (stepReduction h A i) k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |(Pr[= true | success (fresh k) (native k) (publicSamples k) (A k) (i k)]).toReal - 1/2|) := by
  refine negligible_of_le ?_ (twice_negligible (stepReduction h A i) ht)
  intro k
  exact ENNReal.ofReal_le_ofReal (step_eq (h k) _ _ _ (A k) (i k) (hi k)).le

def reduction (k : ℕ) := reduce (h k) (native k) (publicSamples k) (A k)

variable [∀ k, NeZero (d k)]

noncomputable def residualBias (k : ℕ) :=
  firstBias (h k) (fresh k) (native k) (publicSamples k) (A k)

theorem circular_iff_first
    (ht : negligible (fun k ↦ ENNReal.ofReal (narrowCost (reduction h A) k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residualBias h A k)) := by
  have hc := twice_negligible (reduction h A) ht
  constructor
  · intro ha
    refine negligible_of_le ?_ (negligible_ofReal_add ha hc)
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (reverse_bound (h k) _ _ _ (A k))
    rw [mean_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (NeZero.pos (d k) : 1 ≤ d k))
  · intro hp
    let P : Polynomial ℕ := 2 * (Polynomial.X + 1) ^ 5
    have he (k : ℕ) : P.eval k = dimension k := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    have hm : negligible (fun k ↦ ENNReal.ofReal
        (remaining (h k) (fresh k) (native k) (publicSamples k) (A k))) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hp P)
      intro k
      rw [mean_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, he]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h k)) (by positivity)
    refine negligible_of_le ?_ (negligible_ofReal_add hm hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (main_bound (h k) _ _ _ (A k))

def size (k : ℕ) := scale k ^ 4

instance size_ne (k : ℕ) : NeZero (size k) :=
  ⟨by have := scale_pos k; unfold size; positivity⟩

theorem fits (k : ℕ) : size k ≤ dimension k := by
  simp only [size, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, mul_one]
  exact (Nat.pow_le_pow_right (scale_pos k) (by decide : 4 ≤ 5)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem circular_iff_quartic
    (ht : negligible (fun k ↦ ENNReal.ofReal (narrowCost (reduction fits A) k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residualBias fits A k)) :=
  circular_iff_first fits A ht

end FormalProof4FHE.LWE.GSWOneCircular.Prefix
