import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleWalsh

/-! # Only simultaneous omitted frequencies remain for binary factors -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique
  Extrapolate GSWQuadraticPreimageGSW

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "V" => (Fin n → ZMod q)
local notation "R" => Raw g p d n


variable (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)
local notation "W" => Outside g p d n


local notation "B" => Bits d

def binaryPlans (j : B × B) : Plan g p d n :=
  plans g p e (binaryEmbed j.1, binaryEmbed j.2)

noncomputable def table (z : W) (a u v : B) :=
  gain g p χ D e z a (binaryPlans g p e (u,v) z)

theorem axes (z : W) (a u v : B) (h : u = a ∨ v = a) :
    table g p χ D e z a u v = gain g p χ D e z a (target g p e z a) := by
  rw [table, binaryPlans, law, changeAt]
  have hz : join e (ZMod q) (0,0) = 0 := by
    funext i
    obtain ⟨t,rfl⟩ := e.surjective i
    cases t <;> simp [join]
  have he : perturb g p e (factors a (binaryEmbed u,binaryEmbed v)) = 0 := by
    change form g p (join e _ (binaryEmbed a - binaryEmbed u,0))
      (join e _ (binaryEmbed a - binaryEmbed v,0)) = 0
    rcases h with rfl | rfl <;> rw [sub_self,hz] <;> funext i <;>
      refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      simp [form] <;> rfl
  rw [he,sub_zero,target]

variable (A H : Outside g p d n → Bits d → Finset (Bits d))

noncomputable def residualBox :=
  -(𝔼 z, 𝔼 a, box (A z a)ᶜ (H z a)ᶜ a (table g p χ D e z a))

theorem reduction (L : ℕ)
    (ha : ∀ z a, Parity.emptyBits ∈ A z a) (hh : ∀ z a, Parity.emptyBits ∈ H z a)
    (hc : ∀ z a, (A z a).card * (H z a).card ≤ L) :
    (Direct.curve g p χ D ∅ - residualBox g p χ D e A H)^2 ≤
      (16 * L : ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) χ)
        (RandomPlan.sample g p D e (binaryPlans g p e)) := by
  have ht (z : W) (a : B) := corner (A z a) (H z a) a (table g p χ D e z a)
    (gain g p χ D e z a (target g p e z a)) (ha z a) (hh z a)
    (fun v ↦ axes g p χ D e z a a v (.inl rfl)) (fun u ↦ axes g p χ D e z a u a (.inr rfl))
  rw [origin g p χ D e,residualBox,sub_neg_eq_add,← Finset.expect_add_distrib]
  simp only [← Finset.expect_add_distrib,ht]
  have hs (z : W) (a : B) :
      (box (A z a) (H z a) a (table g p χ D e z a))^2 ≤
        (L:ℝ) * (𝔼 u, 𝔼 v, (table g p χ D e z a u v)^2) := by
    refine (project_sq (A z a) a _).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun u _ ↦
      project_sq (H z a) a (table g p χ D e z a u)) (by positivity)).trans ?_
    rw [← Finset.mul_expect, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc z a)
      (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  refine (Tangent.mean_square _).trans ?_
  refine le_trans (Finset.expect_le_expect fun z _ ↦ (Tangent.mean_square _).trans
    (Finset.expect_le_expect fun a _ ↦ hs z a)) ?_
  simp only [← Finset.mul_expect]
  have he : (𝔼 z, 𝔼 a, 𝔼 u, 𝔼 v, (table g p χ D e z a u v)^2) =
      𝔼 x, (RandomPlan.response g p χ D e (binaryPlans g p e) x)^2 := by
    conv_rhs => rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    simp only [← Finset.univ_product_univ, Finset.expect_product, RandomPlan.response,table]
  rw [he, RandomPlan.moment, advantage_eq_boolDistAdvantage, mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
