module
public import FormalProof4FHE.HasteBoots.HayateWave

@[expose] public section
/-!
# Averaging over replacement answers

The sum over addresses has no normalization. The average over
answers is uniform. In particular a superposition of addresses
has total squared weight at most one across all addresses.
-/
namespace FormalProof4FHE.HasteBoots.HayateAverage

open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {D Y : Type} [Fintype D] [Fintype Y]

def mean (v : Y → ℝ) := (∑ y, v y) / Fintype.card Y

theorem mono {u v : Y → ℝ} (h : ∀ y, u y ≤ v y) : mean u ≤ mean v :=
  div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (by positivity)

theorem const [Nonempty Y] (a : ℝ) : mean (fun _ : Y => a) = a := by
  have hc : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  simp [mean,nsmul_eq_mul,hc]

theorem le [Nonempty Y] {v : Y → ℝ} {a : ℝ} (h : ∀ y, v y ≤ a) : mean v ≤ a :=
  (mono h).trans_eq (const _)

theorem add (u v : Y → ℝ) : mean (fun y => u y + v y) = mean u + mean v := by
  rw [mean,sum_add_distrib,add_div,mean,mean]

theorem mul (a : ℝ) (v : Y → ℝ) : mean (fun y => a * v y) = a * mean v := by
  rw [mean,← mul_sum,mean,mul_div_assoc]

theorem sum_mean (v : D → Y → ℝ) : (∑ x, mean (v x)) = mean (fun y => ∑ x, v x y) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem comm (v : D → Y → ℝ) :
    (mean fun x => mean (v x)) = mean fun y => mean fun x => v x y := by
  simp only [mean,← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem permutation (e : (D × Y) ≃ (D × Y)) (v : D × Y → ℝ) :
    (mean fun d => mean fun y => v (e (d,y))) = mean fun d => mean fun y => v (d,y) := by
  simp only [mean,← sum_div,← Fintype.sum_prod_type']
  rw [Equiv.sum_comp]

def rms (v : D → Y → ℝ) := √(∑ x, mean fun y => v x y ^ 2)

theorem pos (v : D → Y → ℝ) : 0 ≤ rms v := Real.sqrt_nonneg _

theorem square (v : D → Y → ℝ) : rms v ^ 2 = ∑ x, mean fun y => v x y ^ 2 :=
  Real.sq_sqrt (by unfold mean; positivity)

theorem expand (v : D → Y → ℝ) :
    rms v = √(∑ a : D × Y, ‖v a.1 a.2‖ ^ 2) / √(Fintype.card Y) := by
  simp only [rms,mean,← sum_div,Real.sqrt_div (by positivity : (0 : ℝ) ≤ ∑ x, ∑ y, v x y ^ 2),
    Fintype.sum_prod_type,Real.norm_eq_abs,sq_abs]

theorem larger {u v : D → Y → ℝ} (hu : ∀ x y, 0 ≤ u x y) (le : ∀ x y, u x y ≤ v x y) :
    rms u ≤ rms v :=
  Real.sqrt_le_sqrt (sum_le_sum fun x _ => mono fun y => pow_le_pow_left₀ (hu x y) (le x y) _)

theorem scale (v : D → Y → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    rms (fun x y => c * v x y) = c * rms v := by
  simp only [rms,mul_pow,mul,← mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem triangle (u v : D → Y → ℝ) :
    rms (fun x y => u x y + v x y) ≤ rms u + rms v := by
  rw [expand,expand,expand,← add_div]
  exact div_le_div_of_nonneg_right (Matrix.sqrt_sum_norm_add_sq_le
    (fun a : D × Y => u a.1 a.2) (fun a => v a.1 a.2)) (Real.sqrt_nonneg _)

theorem from_sq (v : D → Y → ℝ) {b : ℝ} (h : ∑ x, mean (fun y => v x y ^ 2) ≤ b) :
    rms v ≤ √b := Real.sqrt_le_sqrt h

end
end FormalProof4FHE.HasteBoots.HayateAverage
