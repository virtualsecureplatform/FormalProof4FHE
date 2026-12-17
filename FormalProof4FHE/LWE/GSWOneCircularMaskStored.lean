import FormalProof4FHE.LWE.GSWOneCircularMaskOrthogonal

/-! # Removing compressed mask dependence from the original fresh stored-key game -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Restriction GSWSelfKey Prediction GSWSampling Extrapolate Tangent.Clique

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "V" => (Fin M → ZMod q)
local notation "Mat" => Masks q n M
local notation "Z" => (fun s : Bits n ↦ Direct.signal g p s ∅)

noncomputable def smooth (A : Mat) (x : V) :=
  (Pr[= true | (ProbComp.sampleIID M χ >>= fun e ↦ liftObserver g n p D (A, x + e))]).toReal

theorem signed :
    Direct.curve g p χ D ∅ = 𝔼 A, offsetMean Z (smooth g p χ D A) A := by
  rw [Direct.curve]
  unfold offsetMean
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [score, Tangent.Twin.fixed, bind_assoc, pure_bind, Direct.observe, contrast, smooth,
    Finset.expect_sub_distrib]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [add_right_comm _ _ (Direct.signal g p s ∅)]

variable {ι : Type} [Fintype ι] (tag : Masks q n (errorCount g n p) → ι)
  (G : ι → (Fin (errorCount g n p) → ZMod q) → ℝ)

noncomputable def residual :=
  𝔼 A, offsetMean Z (smooth g p χ D A - G (tag A)) A

theorem remove (hg : ∀ i x, G i x ∈ Set.Icc (0:ℝ) 1) :
    |advantage g n p χ D - (|residual g p χ D tag G|)| ≤
      Real.sqrt ((Fintype.card ι : ℝ) / 2^n) := by
  rw [← Direct.origin, signed]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have he (A : Mat) : offsetMean Z (smooth g p χ D A - G (tag A)) A =
      offsetMean Z (smooth g p χ D A) A - offsetMean Z (G (tag A)) A := by
    rw [offsetMean, offsetMean, offsetMean, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    simp only [contrast, Pi.sub_apply]
    ring
  simp only [residual, he, Finset.expect_sub_distrib, sub_sub_cancel]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact selected Z tag G hg

theorem compressed (K : ι → V → ProbComp Bool)
    (factor : ∀ A x, liftObserver g n p D (A,x) = K (tag A) x) :
    (advantage g n p χ D)^2 ≤ (Fintype.card ι : ℝ) / 2^n := by
  let H := fun i x ↦ (Pr[= true | (ProbComp.sampleIID M χ >>= fun e ↦ K i (x + e))]).toReal
  have he (A : Mat) : smooth g p χ D A = H (tag A) := by
    funext x
    simp only [smooth, factor, H]
  rw [← Direct.origin, sq_abs, signed]
  simp_rw [he]
  refine selected Z tag H fun i x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩
  change _ ≤ (1:ℝ≥0∞).toReal
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

end FormalProof4FHE.LWE.GSWOneCircular.Mask
