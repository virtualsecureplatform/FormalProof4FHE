import FormalProof4FHE.LWE.GSWOneCircularMaskMoment

/-! # Removing any low-dimensional body subspace from the full stored-key game -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Restriction GSWSelfKey Prediction GSWSampling Tangent.Clique

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "E" => EuclideanSpace ℝ V
local notation "Z" => (fun s : Bits n ↦ Direct.signal g p s ∅)

noncomputable def centered (A : Mat) : E :=
  WithLp.toLp 2 (fun x ↦ 2 * smooth g p χ D A x - 1)

theorem centered_norm (A : Mat) :
    ‖centered g p χ D A‖^2 ≤ (Fintype.card V : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1:ℝ)) fun x _ ↦ ?_).trans_eq (by simp)
  rw [Real.norm_eq_abs, sq_abs]
  change (2 * smooth g p χ D A x - 1)^2 ≤ 1
  have hl : 0 ≤ smooth g p χ D A x := ENNReal.toReal_nonneg
  have hu : smooth g p χ D A x ≤ (1:ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [ENNReal.toReal_one] at hu
  nlinarith

theorem centered_gap :
    (𝔼 A, functional Z A (centered g p χ D A)) = 2 * Direct.curve g p χ D ∅ := by
  rw [signed, Finset.mul_expect]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  change offsetMean Z _ A = _
  rw [offsetMean, offsetMean, Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [contrast, centered, PiLp.toLp_apply]
  ring

theorem zero_signal : Z (fun _ ↦ false) = 0 := by
  have hb : (binaryEmbed (fun _ : Fin n ↦ false) : Fin n → ZMod q) = 0 := by
    ext; simp [binaryEmbed]
  have he : (Tangent.Clique.offset (fun _ : Fin n ↦ false) ∅ : Fin n → ZMod q) = 0 := by
    ext; simp [Tangent.Clique.offset]
  simp [Direct.signal, hb, he]

variable (U : Submodule ℝ (EuclideanSpace ℝ (Fin (errorCount g n p) → ZMod q)))

noncomputable def tail :=
  (𝔼 A, functional Z A (centered g p χ D A -
    (U.orthogonalProjectionOnto (centered g p χ D A) : E))) / 2

theorem projected :
    (Direct.curve g p χ D ∅ - tail g p χ D U)^2 ≤
      (Module.finrank ℝ U : ℝ) / 2^n := by
  let X := fun A ↦ U.orthogonalProjectionOnto (centered g p χ D A)
  have hx (A : Mat) : ‖X A‖^2 ≤ (Fintype.card V : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le _) 2).trans
      (centered_norm g p χ D A)
  have he : (𝔼 A, functional Z A (X A)) =
      2 * (Direct.curve g p χ D ∅ - tail g p χ D U) := by
    simp only [tail, map_sub, Finset.expect_sub_distrib, centered_gap, X]
    ring
  have hb := subspace Z (zero_signal g p) U X hx
  rw [he, mul_pow, mul_div_assoc] at hb
  linarith

theorem remove_subspace :
    |advantage g n p χ D - (|tail g p χ D U|)| ≤
      Real.sqrt ((Module.finrank ℝ U : ℝ) / 2^n) := by
  rw [← Direct.origin]
  refine (abs_abs_sub_abs_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  exact projected g p χ D U

theorem low_rank (h : ∀ A, centered g p χ D A ∈ U) :
    (advantage g n p χ D)^2 ≤ (Module.finrank ℝ U : ℝ) / 2^n := by
  have he (A : Mat) : (U.orthogonalProjectionOnto (centered g p χ D A) : E) =
      centered g p χ D A :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,h A⟩ : U))
  rw [← Direct.origin, sq_abs]
  simpa only [tail, he, sub_self, map_zero, Finset.expect_const Finset.univ_nonempty,
    zero_div, sub_zero] using projected g p χ D U

end FormalProof4FHE.LWE.GSWOneCircular.Mask
