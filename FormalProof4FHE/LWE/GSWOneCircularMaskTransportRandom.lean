import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFamily

/-! # Random reversible plans with analysis-only weights of bounded second moment -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique Extrapolate

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
  {J : Type} [Fintype J] [SampleableType J] (C : J → Plan g p d n)

abbrev Point (J : Type) (g : GSWGadget.Parameters q) (p d n : ℕ) :=
  J × Outside g p d n × Bits d

local notation "M" => errorCount g n p
local notation "S" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d (M+M) χ)
local notation "X" => Point J g p d n

def sample := Color.mix fun j ↦ test g p D e (C j)

noncomputable def response (x : X) :=
  gain g p χ D e x.2.1 x.2.2 (C x.1 x.2.1)

theorem moment :
    (𝔼 x, (response g p χ D e C x)^2) = 16 * delta S U (sample g p D e C) := by
  rw [sample, Color.mix_delta, Finset.mul_expect]
  simp only [response, ← Finset.univ_product_univ, Finset.expect_product, ← energy]

variable (w : Point J g p d n → ℝ)

noncomputable def unexplained :=
  𝔼 x : Point J g p d n, (gain g p χ D e x.2.1 x.2.2 (target g p e x.2.1 x.2.2) -
    w x * response g p χ D e C x)

theorem bound (L : ℝ) (hw : (𝔼 x, (w x)^2) ≤ L) :
    (Direct.curve g p χ D ∅ - unexplained g p χ D e C w)^2 ≤
      (16 * L) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (sample g p D e C) := by
  have ht : (𝔼 x : Point J g p d n, gain g p χ D e x.2.1 x.2.2 (target g p e x.2.1 x.2.2)) =
      Direct.curve g p χ D ∅ := by
    rw [origin g p χ D e]
    simp only [← Finset.univ_product_univ, Finset.expect_product,
      Finset.expect_const Finset.univ_nonempty]
  rw [unexplained, Finset.expect_sub_distrib, ht, sub_sub_cancel, advantage_eq_boolDistAdvantage]
  refine (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ w (response g p χ D e C)).trans ?_
  refine (mul_le_mul_of_nonneg_right hw (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
  rw [moment, mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (by norm_num) ((Finset.expect_nonneg fun _ _ ↦ sq_nonneg _).trans hw))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
