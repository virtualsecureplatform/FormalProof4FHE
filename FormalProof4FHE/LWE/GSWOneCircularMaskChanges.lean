import FormalProof4FHE.LWE.GSWOneCircularMaskShear

/-! # Rank of the changes under missing body shifts -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
open Restriction GSWSelfKey Prediction GSWSampling Tangent.Clique Extrapolate

section Linear
variable {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
  (T : E →ₗ[ℝ] W) (B : Submodule ℝ W)

noncomputable def active := T.kerᗮ ⊓ B.comap T

omit [FiniteDimensional ℝ E] in
theorem dimension_le [FiniteDimensional ℝ B] :
    Module.finrank ℝ (active T B) ≤ Module.finrank ℝ B := by
  let f : active T B →ₗ[ℝ] B :=
    (T.comp (active T B).subtype).codRestrict B (fun x ↦ x.property.2)
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective f from ?_)
  intro x y h
  have he : T (x : E) = T (y : E) := congrArg Subtype.val h
  have hk : (x : E) - (y : E) ∈ T.ker := by rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have ho : (x : E) - (y : E) ∈ T.kerᗮ :=
    T.kerᗮ.sub_mem x.property.1 y.property.1
  apply Subtype.ext
  exact sub_eq_zero.mp (show (x : E) - (y : E) ∈ (⊥ : Submodule ℝ E) by
    rw [← T.ker.orthogonal_disjoint.eq_bot]
    exact ⟨hk,ho⟩)

theorem preserve (x : E) : T (T.kerᗮ.starProjection x) = T x := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := T.kerᗮ) x
  rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h.symm

end Linear

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (L : Masks q n (errorCount g n p))
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "Body" => EuclideanSpace ℝ V

noncomputable def changes : Body →ₗ[ℝ] (Bits n → V → ℝ) where
  toFun x s y := x (y + missing g p L s) - x y
  map_add' x y := by
    funext s v
    simp only [Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c x := by
    funext s v
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub]

theorem respect (x y : Body) (h : changes g p L x = changes g p L y) (A : Mat) :
    functional (missing g p L) A x = functional (missing g p L) A y := by
  change offsetMean _ _ _ = offsetMean _ _ _
  unfold offsetMean
  exact Finset.expect_congr rfl fun s _ ↦
    congrFun (congrFun h s) (vecMul (binaryEmbed s) A)

noncomputable def space := Submodule.span ℝ
  (Set.range fun A ↦ changes g p L (centered g p χ D A))

noncomputable def rank := Module.finrank ℝ (space g p χ D L)

theorem squared :
    (Direct.curve g p χ D ∅ - 2 * gap g p χ D L)^2 ≤
      (rank g p χ D L : ℝ) / 2^n := by
  let T := changes g p L
  let B := space g p χ D L
  let Y := fun A : Mat ↦ centered g p χ D (A-L)
  let X : Mat → active T B := fun A ↦ ⟨T.kerᗮ.starProjection (Y A),
    (T.kerᗮ.orthogonalProjectionOnto (Y A)).property,
    show T (T.kerᗮ.starProjection (Y A)) ∈ B by
      rw [preserve]
      exact Submodule.subset_span ⟨A-L,rfl⟩⟩
  have hx (A : Mat) : ‖X A‖^2 ≤ (Fintype.card V : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (T.kerᗮ.norm_orthogonalProjectionOnto_apply_le (Y A))
      2).trans (centered_norm g p χ D (A-L))
  have he (A : Mat) : functional (missing g p L) A (X A) =
      functional (missing g p L) A (centered g p χ D (A-L)) :=
    respect g p L _ _ (preserve T (Y A)) A
  have hb := subspace (missing g p L) (zero g p L) (active T B) X hx
  simp_rw [he] at hb
  rw [identity, mul_pow, mul_div_assoc] at hb
  refine le_trans (b := (Module.finrank ℝ (active T B) : ℝ) / 2^n) (by linarith) ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (dimension_le T B)) (by positivity)

noncomputable def cost :=
  LearningWithErrors.realAdvantage (binary n M χ) (test g p D L)

theorem finite :
    advantage g n p χ D ≤ 2 * cost g p χ D L +
      Real.sqrt ((rank g p χ D L : ℝ) / 2^n) := by
  have he : cost g p χ D L = |gap g p χ D L| := by
    rw [cost, advantage_eq_boolDistAdvantage]
    rfl
  have ht : |2 * gap g p χ D L| = 2 * |gap g p χ D L| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Direct.origin, he, add_comm, ← ht]
  have h := abs_sub_le (Direct.curve g p χ D ∅) (2 * gap g p χ D L) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans ?_
  refine add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl
  rw [sq_abs]
  exact squared g p χ D L

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
