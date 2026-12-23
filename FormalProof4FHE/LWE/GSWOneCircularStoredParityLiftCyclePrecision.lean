import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCyclePrefix

/-! # Amplifying the precision of the endpoint bound -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


open Filter
open scoped Topology
open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def horizon (R : Polynomial ℕ) := Polynomial.C 16 * (size*size) * R^2

theorem horizon_eval (R : Polynomial ℕ) (j : ℕ) :
    (horizon R).eval j = 16 * (dimension j * dimension j) * (R.eval j)^2 := by
  simp only [horizon,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,size_eq]

theorem precision {r g : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ R : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal (f j ((horizon R).eval j))))
    (hg : negligible (fun j ↦ ENNReal.ofReal (g j)))
    (h : ∀ j, 7 ≤ j → ∀ t L : ℕ, 0 < L → 16 * (dimension j*dimension j) * L^2 ≤ t →
      r j ≤ t * f j t + (((dimension j*dimension j : ℕ):ℝ) * (4 / (L:ℝ)) + g j)) :
    negligible (fun j ↦ ENNReal.ofReal (r j)) := by
  let P := size*size
  let v := fun j ↦ max (r j) 0
  have hr (j) : 0 ≤ v j := le_max_right _ _
  suffices negligible (fun j ↦ ENNReal.ofReal (v j)) from
    negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (le_max_left _ _)) this
  rw [negligible_ofReal_iff hr]
  intro b
  let R : Polynomial ℕ := Polynomial.C 4 * (P + 1) * (Polynomial.X + 1)^(b+1)
  have he (j : ℕ) : ((R.eval j : ℕ):ℝ) = 4 * (((P.eval j : ℕ):ℝ)+1) * ((j:ℝ)+1)^(b+1) := by
    simp [R]
  let u := fun j ↦ max ((((horizon R).eval j : ℕ):ℝ) * f j ((horizon R).eval j) + g j) 0
  have hu (j) : 0 ≤ u j := le_max_right _ _
  have hn : negligible (fun j ↦ ENNReal.ofReal (u j)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add (scaled (horizon R) (hf R)) hg)
    intro j
    unfold u
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  have ht := (negligible_ofReal_iff hu).mp hn b
  have hs : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hs
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hr j)) ?_ hj
  filter_upwards [eventually_ge_atTop 7] with j hj'
  have hp : 0 < R.eval j := by simp [R]
  have hv : v j ≤ u j + ((P.eval j : ℕ):ℝ) * (4 / ((R.eval j : ℕ):ℝ)) := by
    refine max_le ?_ (by have := hu j; positivity)
    apply (h j hj' _ _ hp (horizon_eval R j).ge).trans
    rw [show P.eval j = dimension j * dimension j by simp only [P,Polynomial.eval_mul,size_eq]]
    rw [add_comm _ (g j),← add_assoc]
    exact add_le_add (le_max_left _ _) le_rfl
  refine (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [he,pow_succ,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := mul_le_mul (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ j)
    (show (j:ℝ) ≤ j+1 by linarith) b) (show ((P.eval j : ℕ):ℝ) ≤ P.eval j + 1 by linarith)
    (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (j:ℝ)+1)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
