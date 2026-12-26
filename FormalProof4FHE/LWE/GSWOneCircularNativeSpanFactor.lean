import FormalProof4FHE.LWE.GSWOneCircularNativeSpanBand

/-! # A mean-square bound for real factorizations of conditional tests -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open LeftoverHash (binarySubsetSum)
variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "B" => Bits n
local notation "C" => Fin n → G
local notation "groupSize" => (Fintype.card G:ℝ)
local notation "Table" => Bits n → (Fin n → G) → G → ℝ

theorem bessel {I : Type} [Fintype I] [LinearOrder I] (x : I → Bool) (J : (I → G) → ℝ) :
    ∑ y, (PlantedMasks.delta x y J)^2 ≤ groupSize * 𝔼 T, (J T)^2 := by
  let a := fun y ↦ PlantedMasks.delta x y J
  have ht : (𝔼 T, 2 * groupSize * (PlantedMasks.blend x a T * J T)) ≤
      𝔼 T, ((PlantedMasks.blend x a T)^2 + groupSize^2 * (J T)^2) := by
    apply Finset.expect_le_expect
    intro T _
    nlinarith only [sq_nonneg (PlantedMasks.blend x a T - groupSize * J T)]
  rw [← Finset.mul_expect,PlantedMasks.pair_mean,Finset.expect_add_distrib,
    ← Finset.mul_expect] at ht
  have he := PlantedMasks.blend_energy (G := G) x a
  change (∑ y, (a y)^2) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < groupSize)
  rw [show (∑ t, a t * PlantedMasks.delta x t J) = ∑ t, (a t)^2 by simp only [a,sq]] at ht
  linarith only [he,ht]

theorem deviation_energy (J : (C) → G → ℝ) :
    ∑ s : Bits n, (deviation s J)^2 ≤ groupSize * 𝔼 T, 𝔼 z, (J T z)^2 := by
  simp_rw [deviation_eq]
  let f := fun y ↦ (PlantedMasks.delta (mark n) y (lift J))^2
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (prepend (n := n) false))) (f := f)
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image (prepend_injective _).injOn] at h
  refine h.trans ((bessel (mark n) (lift J)).trans_eq ?_)
  rw [separate (fun T ↦ (lift J T)^2)]
  simp only [lift_prepend]

noncomputable def profile (J : (C) → G → ℝ) (s : B) :=
  𝔼 T, J T (binarySubsetSum T s)

noncomputable def fluctuation (J : (C) → G → ℝ) (s : B) :=
  profile J s - 𝔼 t, profile J t

theorem fluctuation_energy (J : (C) → G → ℝ) :
    (𝔼 s : Bits n, (fluctuation J s)^2) ≤ groupSize * (𝔼 T, 𝔼 z, (J T z)^2) / 2^n := by
  rw [Fintype.expect_eq_sum_div_card,show (2:ℝ)^n = (Fintype.card (Bits n) : ℝ) by simp [Bits]]
  exact div_le_div_of_nonneg_right ((shift_energy (profile J) _).trans
    (deviation_energy J)) (by positivity)

variable {I : Type} [Fintype I]

noncomputable def productScore (u : I → (C) → G → ℝ) (v : I → (B) → ℝ) (s : B) (T : C) (z : G) :=
  ∑ i, u i T z * v i s

theorem fluctuation_linear (u : I → (C) → G → ℝ) (v : I → (B) → ℝ) (s t : B) :
    fluctuation (productScore u v s) t = ∑ i, fluctuation (u i) t * v i s := by
  simp only [fluctuation,profile,productScore,Finset.expect_sum_comm,
    ← Finset.expect_mul,sub_mul,Finset.sum_sub_distrib]

theorem mixed_cauchy {S : Type} [Fintype S] (a b : I → S → ℝ) :
    (𝔼 s, |∑ i, a i s * b i s|)^2 ≤
      (𝔼 s, ∑ i, (a i s)^2) * (𝔼 s, ∑ i, (b i s)^2) := by
  have hu := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : S × I ↦ |a p.2 p.1|)
    (fun p ↦ |b p.2 p.1|)
  simp only [Fintype.sum_prod_type,sq_abs,← abs_mul] at hu
  simp only [Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm]
  rw [sq (Fintype.card S : ℝ)]
  refine div_le_div_of_nonneg_right (le_trans ?_ hu) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _

/-- The squared norm product uses uniform T,z and uniform s separately. -/
noncomputable def factorCost (u : I → (C) → G → ℝ) (v : I → (B) → ℝ) :=
  (𝔼 T, 𝔼 z, ∑ i, (u i T z)^2) * (𝔼 s, ∑ i, (v i s)^2)

theorem factor_bound (u : I → (C) → G → ℝ) (v : I → (B) → ℝ) :
    (𝔼 s, |fluctuation (productScore u v s) s|)^2 ≤ factorCost u v * groupSize / 2^n := by
  simp_rw [fluctuation_linear]
  refine (mixed_cauchy (fun i ↦ fluctuation (u i)) v).trans ?_
  have he : (𝔼 s, ∑ i, (fluctuation (u i) s)^2) ≤
      groupSize * (𝔼 T, 𝔼 z, ∑ i, (u i T z)^2) / 2^n := by
    simp only [Finset.expect_sum_comm,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ fluctuation_energy (u i)
  refine (mul_le_mul_of_nonneg_right he (Finset.expect_nonneg
    (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq ?_
  unfold factorCost
  ring

/-- The left factor need not be bounded pointwise, and can depend on the projection. -/
def Factored (J : Table) (r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (u : I → (C) → G → ℝ) (v : I → (B) → ℝ),
    J = productScore u v ∧ factorCost u v ≤ r

theorem factored_bound (J : Table) {r : ℝ} (h : Factored J r) :
    (𝔼 s, |fluctuation (J s) s|)^2 ≤ r * groupSize / 2^n := by
  obtain ⟨I,hI,u,v,rfl,h⟩ := h
  exact (factor_bound u v).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (by positivity))

omit [AddCommGroup G]

noncomputable def squareMean (J : Table) := 𝔼 T, 𝔼 z, 𝔼 s, (J s T z)^2

theorem via_kernel (J : Table) (K : (B) → (B) → ℝ)
    (h : ∀ T z s, J s T z = applyRow K s (fun t ↦ J t T z)) :
    Factored J (squareMean J * mass K) := by
  let u := J
  let v := fun i s ↦ K s i
  refine ⟨Bits n,inferInstance,u,v,?_,le_of_eq ?_⟩
  · funext s T z
    conv_lhs => rw [h T z s]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  unfold factorCost squareMean
  have he (T : C) (z : G) : (𝔼 s, (J s T z)^2) =
      (∑ i, (u i T z)^2) / (Fintype.card (Bits n) : ℝ) := Fintype.expect_eq_sum_div_card _
  simp only [he,← mul_one_div (∑ _ : Bits n, _) _,← Finset.expect_mul]
  rw [Fintype.expect_eq_sum_div_card (fun s ↦ ∑ i, (v i s)^2)]
  unfold mass v
  ring

noncomputable def tableRank (J : Table) :=
  (Matrix.of (fun p : (Fin n → G) × G ↦ fun s ↦ J s p.1 p.2)).rank

theorem via_rank (J : Table) : Factored J (squareMean J * tableRank J) := by
  obtain ⟨K,hm,h⟩ := matrix_kernel (Matrix.of (fun p : (Fin n → G) × G ↦ fun s ↦ J s p.1 p.2))
  rw [tableRank,← hm]
  exact via_kernel J K (fun T z ↦ h (T,z))

theorem via_band (J : Table) (Z : Finset (Bits n))
    (h : ∀ T z w, w ∉ Z → Switch.Slice.coefficient (fun s ↦ J s T z) w = 0) :
    Factored J (squareMean J * Z.card) := by
  have hm : mass (projection (fun _ ↦ Z)) = Z.card := by
    rw [projection_mass,Finset.expect_const Finset.univ_nonempty]
  rw [← hm]
  apply via_kernel J
  intro T z s
  change (fun t ↦ J t T z) s = _
  rw [← sub_eq_zero,projection_residual (fun _ ↦ Z) s (fun t ↦ J t T z)]
  exact Finset.sum_eq_zero fun w hw ↦ by rw [h T z w (Finset.mem_compl.mp hw),mul_zero]

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
