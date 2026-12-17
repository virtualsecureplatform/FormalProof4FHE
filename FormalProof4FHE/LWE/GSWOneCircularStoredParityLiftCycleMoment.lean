import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleSearchGame

/-! # Second moments for inserting one prescribed step in a random path -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Moment
variable {B : Type} [Fintype B] [Nonempty B] {X : Type} [AddCommGroup X] (T : B → X)

theorem one_sample (f : B → ℝ) (b : B) :
    (f b - (𝔼 i, f i))^2 ≤ (Fintype.card B:ℝ) *
      ((𝔼 i, (f i)^2) - (𝔼 i, f i)^2) := by
  rw [← variance]
  conv_rhs => rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := fun i ↦ (f i - (𝔼 j, f j))^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)

theorem moment (F : X → ℝ) (b : B) (t : ℕ) (x : X) :
    ((t:ℝ)+1) * (heat T F t (x + T b) - heat T F (t+1) x)^2 +
      Fintype.card B * (heat T F (t+1) x)^2 ≤
      Fintype.card B * heat T (fun y ↦ (F y)^2) (t+1) x := by
  induction t generalizing x with
  | zero =>
    have h := one_sample (fun i ↦ F (x + T i)) b
    simp only [heat,Nat.cast_zero]
    linarith only [h]
  | succ t ih =>
    let f := fun i ↦ heat T F (t+1) (x + T i)
    let g := fun i ↦ heat T F t (x + T i + T b) - f i
    let c := (Fintype.card B:ℝ)
    have ha : ((t:ℝ)+1) * (𝔼 i, (g i)^2) + c * (𝔼 i, (f i)^2) ≤
        c * (𝔼 i, heat T (fun y ↦ (F y)^2) (t+1) (x + T i)) := by
      rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib,Finset.mul_expect]
      exact Finset.expect_le_expect (fun i _ ↦ ih _)
    have he : heat T F (t+1) (x + T b) - heat T F (t+1+1) x = 𝔼 i, g i := by
      conv_lhs => rhs; rw [heat]
      rw [heat,← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun i _ ↦ by simp only [g,f,add_right_comm x (T b)]
    have hb : (𝔼 i, g i)^2 ≤ c * ((𝔼 i, (f i)^2) - (𝔼 i, f i)^2) := by
      rw [← he]
      exact one_sample f b
    rw [he,Nat.cast_succ,heat,heat]
    change _ + c * (𝔼 i, f i)^2 ≤ _
    linarith only [hb,ha,mul_le_mul_of_nonneg_left (jensen_sq g) (by positivity : (0:ℝ) ≤ t+1)]

theorem insert_step (F : X → ℝ) (b : B) (t : ℕ) (x : X) :
    (heat T F t (x + T b))^2 ≤ (1 + (Fintype.card B:ℝ) / (t+1)) *
      heat T (fun y ↦ (F y)^2) (t+1) x := by
  let a := heat T F t (x + T b)
  let m := heat T F (t+1) x
  let c := (Fintype.card B:ℝ)
  let s := (t:ℝ)+1
  let r := heat T (fun y ↦ (F y)^2) (t+1) x
  have hm : s * (a-m)^2 + c*m^2 ≤ c*r := moment T F b t x
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < s := by unfold s; positivity
  change a^2 ≤ (1+c/s)*r
  field_simp
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ s+c by positivity),
    sq_nonneg (s*(a-m)-c*m)]

end Moment

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
