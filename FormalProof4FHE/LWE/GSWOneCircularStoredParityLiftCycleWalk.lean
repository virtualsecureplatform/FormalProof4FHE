import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleChain

/-! # Controlling a specified translation by a single random step -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Walk
variable {X B Y : Type} [Fintype X] [AddCommGroup X] [Fintype B] [Nonempty B]
  [Fintype Y] [AddCommGroup Y] (T : B → Y →+ X) (F : X → ℝ)

noncomputable def walk (x : X) := 𝔼 b : B, 𝔼 y : Y, F (x + T b y)

theorem max_shift {ε : ℝ} (h : ∀ x, |walk T F x - F x| ≤ ε)
    (b : B) (y : Y) (x : X) :
    |F (x + T b y) - F x| ≤ Fintype.card B * (ε + ε) := by
  let g := fun x ↦ |F (x + T b y) - F x|
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  let L := fun i ↦ (𝔼 t : Y, F (a + T b y + T i t)) - (𝔼 t : Y, F (a + T i t))
  have hb : L b = 0 := by
    apply sub_eq_zero.mpr
    refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun t ↦ ?_
    rw [Equiv.coe_addLeft,map_add,add_assoc]
  have hm (i) (_ : i ∈ Finset.univ) : 0 ≤ g a - |L i| := by
    unfold L
    rw [← Finset.expect_sub_distrib]
    apply sub_nonneg.mpr
    apply (Finset.abs_expect_le _ _).trans
    refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
    rw [add_right_comm a]
    exact ha _ (Finset.mem_univ _)
  have ht := Finset.single_le_sum hm (Finset.mem_univ b)
  rw [hb,abs_zero,sub_zero,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ] at ht
  have hn : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have hv : (Fintype.card B : ℝ) * |walk T F (a + T b y) - walk T F a| ≤
      ∑ i, |L i| := by
    unfold walk
    rw [← Finset.expect_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_expect_le _ _) (Nat.cast_nonneg _)).trans
    rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ hn]
  have hs : g a ≤ |walk T F (a + T b y) - walk T F a| + (ε + ε) := by
    apply (abs_sub_le _ (walk T F (a + T b y)) _).trans
    rw [abs_sub_comm (F _)]
    have hw := (abs_sub_le (walk T F (a + T b y)) (walk T F a) (F a)).trans
      (add_le_add le_rfl (h a))
    linarith [h (a + T b y)]
  apply (ha x (Finset.mem_univ _)).trans
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]

end Walk

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
