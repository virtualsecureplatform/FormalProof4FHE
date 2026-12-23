import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRandomFamily

/-! # Comparing absolute responses on a fraction of public seeds -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique Extrapolate

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
  {J : Type} [Fintype J] [SampleableType J] (C : J → Plan g p d n)

local notation "M" => errorCount g n p
noncomputable def shortfall {ι : Type} [Fintype ι] (t : ℝ) (f : ι → ℝ) (L K : ℕ) :=
  if 1 ≤ (L:ℝ) * (𝔼 i, if t^2 ≤ K * (f i)^2 then (1:ℝ) else 0) then 0 else t^2

theorem compare {ι : Type} [Fintype ι] (t : ℝ) (f : ι → ℝ) (L K : ℕ) :
    t^2 ≤ shortfall t f L K + ((L:ℝ)*K) * (𝔼 i, (f i)^2) := by
  unfold shortfall
  split
  next h =>
    rw [zero_add, mul_assoc, Finset.mul_expect]
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg t)
    rw [one_mul, mul_assoc, Finset.expect_mul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun i _ ↦ ?_)
      (by positivity))
    split
    · rwa [one_mul]
    rw [zero_mul]
    positivity
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))

noncomputable def missed (L K : ℕ) :=
  𝔼 z, 𝔼 a, shortfall (gain g p χ D e z a (target g p e z a))
    (fun j ↦ gain g p χ D e z a (C j z)) L K

theorem advantage_sq (L K : ℕ) :
    (advantage g n p χ D)^2 ≤ missed g p χ D e C L K +
      ((16 * L * K : ℕ) : ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) χ)
        (sample g p D e C) := by
  rw [← Direct.origin, sq_abs, origin g p χ D e]
  refine (Tangent.mean_square _).trans ?_
  refine le_trans (Finset.expect_le_expect fun z _ ↦ (Tangent.mean_square _).trans
    (Finset.expect_le_expect fun a _ ↦ compare _ (fun j ↦ gain g p χ D e z a (C j z)) L K)) ?_
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, missed]
  refine add_le_add le_rfl ?_
  have he : (𝔼 z, 𝔼 a, 𝔼 j, (gain g p χ D e z a (C j z))^2) =
      𝔼 x, (response g p χ D e C x)^2 := by
    conv_lhs => enter [2, z]; rw [Finset.expect_comm]
    rw [Finset.expect_comm]
    simp only [response, ← Finset.univ_product_univ, Finset.expect_product]
  rw [he, moment, advantage_eq_boolDistAdvantage, ← mul_assoc]
  push_cast
  rw [show (L:ℝ)*K*16 = 16*L*K by ring]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan

namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters


variable {r : ℕ → ℕ} {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, SampleableType (J k)]
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (C : ∀ k, J k → Plan (native k) (publicSamples k) (r k) (dimension k))

theorem circular_of_frequency (L K : Polynomial ℕ)
    (hm : negligible (fun k ↦ ENNReal.ofReal (missed (native k) (publicSamples k)
      (fresh k) (D k) (E k) (C k) (L.eval k) (K.eval k))))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D E C k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_add hm
    (negligible_polynomial_mul (wide D E C hc) (16 * L * K)))
  intro k
  refine (ENNReal.ofReal_le_ofReal (advantage_sq (native k) (publicSamples k)
    (fresh k) (D k) (E k) (C k) (L.eval k) (K.eval k))).trans ?_
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp [trial]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.RandomPlan
