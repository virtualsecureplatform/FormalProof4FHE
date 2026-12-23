import FormalProof4FHE.LWE.GSWOneCircularReorderScaling

/-! # A finite bound allowing arbitrarily large coefficients at selected orders -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

variable {n u d : ℕ} (f : Groups n → ℝ) (b : ℝ)
  (hu : 3 ≤ u) (hn : u^2 * (2*d) ≤ n)
  (hf : ∀ S, |f S| ≤ 1) (hb : 0 ≤ b) (hl : ∀ S : Groups n, d ≤ S.card → |f S| ≤ b)

include hu hn hf hb hl in
theorem scaled_pool (x : ℝ) (hx : x ∈ Set.Icc (3/4:ℝ) 1) :
    |f ∅ - pooled u (u^2 * (2*d)) (scaleTable f x)| ≤
      (u:ℝ)^8 * (b + (1/2)^d) := by
  rw [← scale_zero f x]
  refine pool_stable _ _ hn _ fun e ↦ ?_
  rw [on_image]
  let F := fun S : Groups (u^2 * (2*d)) ↦ scaleTable f x (S.map e)
  have he (i : ℕ) : |blend F (pointAt u i)| ≤ b + (1/2)^d := by
    obtain ⟨h1,h2⟩ := scaled_rate hu x hx i
    unfold F
    rw [scale_restrict]
    exact (blend_bound _ b hb (fun S ↦ hf (S.map e)) (d := d)
      (fun S hS ↦ hl _ (by simpa using hS)) _ h1).trans
      (add_le_add le_rfl (damping rfl _ h1 h2))
  have h0 : scaleTable f x ∅ = F ∅ := by simp [F]
  rw [h0,breakdown,forecast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ Finset.range (reach u+1),
    (b + (1/2)^d) * |lag (reach u) (edgePoint u) i|) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)
  · rw [← Finset.mul_sum,edgePoint,total_lag,mul_comm]
    exact mul_le_mul_of_nonneg_right (growth (by omega)) (by positivity)

include hu hn hf hb hl in
theorem sparse_pool (hc : 4*(exceptional f u (u^2 * (2*d))).card ≤ u) :
    |f ∅| ≤ (3:ℝ)^u * ((u:ℝ)^8 * (b + (1/2)^d) +
      ((n+1:ℕ):ℝ) * (u:ℝ)^8 * (1/2)^reach u) := by
  let m := u^2 * (2*d)
  let J := exceptional f u m
  let c := fun j ↦ Color.total f j * kernelAt u j * share n m j
  refine le_trans (b := (3:ℝ)^J.card * _) ?_
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (show J.card ≤ u by unfold J m; omega)) (by positivity))
  refine sparse_bound (by omega : 2 ≤ u) J
    (fun j h ↦ (Finset.mem_filter.mp h).2.1) hc _ c _ ?_
  intro x hx
  exact (abs_sub_le _ (pooled u m (scaleTable f x)) _).trans
    (add_le_add (scaled_pool f b hu hn hf hb hl x hx)
      (scale_prune f (by omega) hn x ⟨by linarith [hx.1],hx.2⟩))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
