import FormalProof4FHE.LWE.GSWOneCircularWeightedCopy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Second moments for secret reuse after weighted extraction -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators RealInnerProductSpace

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Moment
open Recycle Retain

variable {n h q d : ℕ} [NeZero q] (a : ℕ) (f : Bits h → Bits n)
local notation "S" => Bits h
local notation "V" => Vec q d
local notation "M" => Seed q n d
local notation "W" => EuclideanSpace ℝ (Bits h)

theorem uniform (hf : Function.Injective f) (s t : S) (hne : s ≠ t)
    (F : V → ℝ) :
    (𝔼 C : M, F (hash a C (f s) - hash a C (f t))) = 𝔼 z, F z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hf.ne hne)
  let D (C : M) := hash a C (f s) - hash a C (f t)
  have he (w : V) : (𝔼 C, F (D C)) = 𝔼 C, F (D C + w) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (bump i (if f s i then w else -w))) _ _
      fun C ↦ ?_
    simp only [Equiv.coe_addRight, D, change_row]
    cases hs : f s i <;> cases ht : f t i <;> simp [hs,ht] at hi ⊢ <;> congr 1 <;> abel
  have ha (C : M) : (𝔼 z, F (D C + z)) = 𝔼 z, F z :=
    Fintype.expect_equiv (Equiv.addLeft (D C)) _ _ fun _ ↦ rfl
  change (𝔼 C, F (D C)) = _
  refine (Finset.expect_const (Finset.univ_nonempty (α := V)) _).symm.trans ?_
  refine (Finset.expect_congr rfl fun z _ ↦ he z).trans ?_
  rw [Finset.expect_comm]
  simp_rw [ha, Finset.expect_const Finset.univ_nonempty]

theorem collision (hf : Function.Injective f) (s t : S) (x : ℝ) :
    (𝔼 C : M, if hash a C (f s) = hash a C (f t) then x else 0) =
    x / Fintype.card V + if s = t then x - x / Fintype.card V else 0 := by
  by_cases hst : s = t
  · subst t
    simp
  have hu := uniform (d := d) (q := q) a f hf s t hst (fun z ↦ if z = 0 then x else 0)
  simp only [sub_eq_zero] at hu
  rw [hu, Fintype.expect_eq_sum_div_card]
  simp [hst]

noncomputable def weight (x : W) (s : S) : ℝ := x s - 𝔼 t, x t

theorem centered (x : W) : ∑ s, weight x s = 0 := by
  have hp : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp only [weight, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hp, sub_self]

theorem centered_le (x : W) : ∑ s, weight x s ^ 2 ≤ ‖x‖^2 := by
  have h0 := centered x
  let m := 𝔼 t, x t
  have he (s : S) : x s ^ 2 = weight x s ^ 2 + 2*m * weight x s + m^2 := by
    unfold weight m
    ring
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, he, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
    mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

noncomputable def sample (C : M) (z : V) : W →ₗ[ℝ] ℝ where
  toFun x := ∑ s, if hash a C (f s) = z then weight x s else 0
  map_add' x y := by
    simp only [weight, PiLp.add_apply, Finset.expect_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split <;> abel
  map_smul' c x := by
    simp only [weight, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_expect,
      mul_sub, Finset.mul_sum, mul_ite, mul_zero]

theorem square (x : W) (C : M) :
    ∑ z, (sample a f C z x)^2 =
      ∑ s, ∑ t, if hash a C (f s) = hash a C (f t) then weight x s * weight x t else 0 := by
  simp only [sample, LinearMap.coe_mk, AddHom.coe_mk, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (hash a C (f s))]
  · simp [eq_comm, mul_comm]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem second (hf : Function.Injective f) (x : W) :
    (𝔼 C : M, ∑ z, (sample a f C z x)^2) ≤ ‖x‖^2 := by
  simp only [square, Finset.expect_sum_comm, collision a f hf, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.mul_sum, centered, mul_zero, zero_div, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, zero_add]
  refine le_trans ?_ (centered_le x)
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [sq]
  exact sub_le_self _ (div_nonneg (mul_self_nonneg _) (by positivity))

theorem mean_square {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    (𝔼 i, g i)^2 ≤ 𝔼 i, g i ^ 2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1:ℝ)) g

noncomputable def deviation (X : M → V → W) :=
  (𝔼 C : M, ∑ z, sample a f C z (X C z)) / Fintype.card S

theorem subspace (hf : Function.Injective f) (U : Submodule ℝ W)
    (X : M → V → U) (hX : ∀ C z, ‖X C z‖^2 ≤ (Fintype.card S : ℝ)) :
    (deviation a f (fun C z ↦ (X C z).val))^2 ≤
      (Fintype.card V : ℝ) * Module.finrank ℝ U / Fintype.card S := by
  let b := stdOrthonormalBasis ℝ U
  let L := fun (C : M) z ↦ (sample a f C z).comp U.subtype
  let F := fun C z ↦ L C z (X C z)
  let Y := fun C z i ↦ (Fintype.card S : ℝ) * (L C z (b i))^2
  have he (C : M) (z : V) : F C z ^ 2 ≤ ∑ i, Y C z i := by
    change (L C z (X C z))^2 ≤ _
    conv_lhs => rw [← b.sum_repr' (X C z), map_sum]
    simp only [map_smul, smul_eq_mul]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [b.sum_sq_inner_right]
    unfold Y
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (hX C z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hs (C : M) : (∑ z, F C z)^2 ≤ (Fintype.card V : ℝ) * ∑ i, ∑ z, Y C z i := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1:ℝ)) (F C)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.sum_comm (f := fun i z ↦ Y C z i)]
    exact Finset.sum_le_sum fun z _ ↦ he C z
  have hb : (𝔼 C, (∑ z, F C z)^2) ≤
      (Fintype.card V : ℝ) * (Module.finrank ℝ U * (Fintype.card S : ℝ)) := by
    refine (Finset.expect_le_expect fun C _ ↦ hs C).trans ?_
    rw [← Finset.mul_expect, Finset.expect_sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card S : ℝ)) fun i _ ↦ ?_).trans_eq
      (by simp)
    simp only [Y, ← Finset.mul_sum, ← Finset.mul_expect]
    have ht := second (q := q) (d := d) a f hf (b i).val
    rw [show ‖(b i).val‖ = 1 from b.orthonormal.norm_eq_one i, one_pow] at ht
    exact mul_le_of_le_one_right (by positivity) ht
  unfold deviation
  rw [div_pow]
  refine (div_le_div_of_nonneg_right ((mean_square (fun C ↦ ∑ z, F C z)).trans hb)
    (sq_nonneg (Fintype.card S : ℝ))).trans_eq ?_
  field_simp



noncomputable def tail (U : Submodule ℝ W) (X : M → V → W) :=
  fun C z ↦ X C z - (U.orthogonalProjectionOnto (X C z)).val

theorem projection_bound (U : Submodule ℝ W) (X : M → V → W) (hf : Function.Injective f) (hX : ∀ C z, ‖X C z‖^2 ≤ (Fintype.card S : ℝ)) :
    |deviation a f X - deviation a f (tail U X)| ≤
      Real.sqrt ((Fintype.card V : ℝ) * Module.finrank ℝ U / Fintype.card S) := by
  let P := fun C z ↦ U.orthogonalProjectionOnto (X C z)
  have hp (C) (z) : ‖P C z‖^2 ≤ (Fintype.card S : ℝ) := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le _) 2).trans
      (hX C z)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  simp only [deviation, tail, map_sub, Finset.sum_sub_distrib, Finset.expect_sub_distrib,
    sub_div, sub_sub_cancel]
  exact subspace a f hf U P hp


theorem evaluate (X : M → V → W) :
    deviation a f X = (𝔼 C, 𝔼 s, X C (hash a C (f s)) s) -
      (𝔼 C, 𝔼 s, 𝔼 t, X C (hash a C (f s)) t) := by
  unfold deviation
  rw [← Finset.expect_sub_distrib, Finset.expect_div]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  rw [← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card]
  congr 1
  simp only [sample, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  simp [weight]

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Moment
