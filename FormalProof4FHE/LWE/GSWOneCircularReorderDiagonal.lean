import FormalProof4FHE.LWE.GSWOneCircularReorderSummaryFamily
import FormalProof4FHE.LWE.GSWOneCircularMaskSubspace

/-! # Bounding the diagonal of projected rows by average dimension and mean square -/

open scoped BigOperators RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal

variable {I S : Type} [Fintype I] [Fintype S]
local notation "V" => EuclideanSpace ℝ I

noncomputable def leverage (U : Submodule ℝ V) (i : I) :=
  Real.sqrt (∑ j, (((stdOrthonormalBasis ℝ U) j).val i)^2)

theorem total (U : Submodule ℝ V) :
    ∑ i, (leverage U i)^2 = (Module.finrank ℝ U:ℝ) := by
  let b := stdOrthonormalBasis ℝ U
  have h (j) : ∑ i, ((b j).val i)^2 = 1 := by
    have hn : ‖(b j).val‖ = 1 := b.orthonormal.norm_eq_one j
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
      (show ‖(b j).val‖^2 = (1:ℝ) by rw [hn, one_pow])
  have he (i : I) : (leverage U i)^2 = ∑ j, ((b j).val i)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [he]
  rw [Finset.sum_comm]
  simp [h]

noncomputable def coord (i : I) : V →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def project (U : Submodule ℝ V) (x : V) : V :=
  U.orthogonalProjectionOnto x

theorem pointwise (U : Submodule ℝ V) (x : V) (i : I) :
    |project U x i| ≤ ‖x‖ * leverage U i := by
  let b := stdOrthonormalBasis ℝ U
  let f := (coord i).comp U.subtype
  let y := U.orthogonalProjectionOnto x
  have ht : 0 ≤ leverage U i := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  change (f y)^2 ≤ _
  conv_lhs => rw [← b.sum_repr' y, map_sum]
  simp only [map_smul,smul_eq_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [b.sum_sq_inner_right,leverage,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le x) 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem average [Nonempty I] (U : S → Submodule ℝ V) (X : S → I → V) :
    (𝔼 s, 𝔼 i, |project (U s) (X s i) i|)^2 ≤
      (𝔼 s, (Module.finrank ℝ (U s):ℝ)) * 𝔼 s, 𝔼 i, 𝔼 j, (X s i j)^2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : S × I ↦ leverage (U z.1) z.2) (fun z ↦ ‖X z.1 z.2‖)
  simp only [← Finset.univ_product_univ,Finset.expect_product] at h
  refine le_trans (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_ 2) (h.trans_eq ?_)
  · refine Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun i _ ↦ ?_
    rw [mul_comm]
    exact pointwise _ _ _
  have ha (s : S) : (𝔼 i, (leverage (U s) i)^2) =
      (Module.finrank ℝ (U s):ℝ) / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card,total]
  have hb (s : S) (i : I) : (𝔼 j, (X s i j)^2) = ‖X s i‖^2 / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card,PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs,sq_abs]
  simp_rw [ha,hb]
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
