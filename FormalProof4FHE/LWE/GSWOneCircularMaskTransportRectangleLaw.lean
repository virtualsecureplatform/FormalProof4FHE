import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangle

/-! # Response law under uniform independent rectangular factors -/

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

noncomputable def changeAt (z : W) (a : Bits d) (j : Seed q d) :=
  gain g p χ D e z a (Equiv.addRight (0,
    Direct.signal g p (join e Bool (a,z.1)) ∅ - perturb g p e j))

theorem zero (z : W) (a : Bits d) :
    changeAt g p χ D e z a 0 = gain g p χ D e z a (target g p e z a) := by
  have hz : join e (ZMod q) (0,0) = 0 := by
    funext i
    obtain ⟨t,rfl⟩ := e.surjective i
    cases t <;> simp [join]
  have h : perturb g p e 0 = 0 := by
    change form g p (join e _ (0,0)) (join e _ (0,0)) = 0
    rw [hz]
    funext i
    refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      simp [form] <;> rfl
  rw [changeAt,h,sub_zero,target]

theorem law (z : W) (a : Bits d) (j : Seed q d) :
    gain g p χ D e z a (plans g p e j z) =
      changeAt g p χ D e z a (factors a j) := by
  unfold changeAt gain
  congr 1
  let P := patch g p e z.1 j
  let F := Equiv.subRight P.1
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Twin.fixed, bind_assoc, pure_bind]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross F F.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  apply congrArg (fun X ↦ evalDist (observe g p D e z X))
  change (A - P.1, vecMul (binaryEmbed a) A + f - P.2) =
    (A - P.1 + 0, vecMul (binaryEmbed a) (A - P.1) + f +
      (Direct.signal g p (join e Bool (a,z.1)) ∅ - perturb g p e (factors a j)))
  rw [add_zero, vecMul_sub, ← phase]
  unfold P
  congr 1
  abel

theorem average (z : W) (a : Bits d) (f : ℝ → ℝ) :
    (𝔼 j, f (changeAt g p χ D e z a j)) =
      𝔼 j, f (gain g p χ D e z a (plans g p e j z)) := by
  symm
  exact Fintype.expect_equiv (factors a) _ _ fun j ↦ congrArg f (law g p χ D e z a j)

theorem square :
    (𝔼 z, 𝔼 a, 𝔼 j, (changeAt g p χ D e z a j)^2) =
      16 * delta (LearningWithErrors.distr (binary d (M+M) χ))
        (LearningWithErrors.uniformDistr (binary d (M+M) χ))
        (RandomPlan.sample g p D e (plans g p e)) := by
  rw [← RandomPlan.moment]
  have h (z : W) (a : Bits d) := average g p χ D e z a (fun t ↦ t^2)
  simp_rw [h]
  conv_lhs => enter [2, z]; rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  simp only [RandomPlan.response, ← Finset.univ_product_univ, Finset.expect_product]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle
