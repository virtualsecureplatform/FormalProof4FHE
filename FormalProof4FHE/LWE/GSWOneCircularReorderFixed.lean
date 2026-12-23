import FormalProof4FHE.LWE.GSWOneCircularReorderAdaptive

/-! # Reducing the signed two-sample experiment to two ordinary Boolean tests -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
open Extrapolate BinaryGuessCheck

variable {α β : Type} (U : ProbComp β) (A B : β → ProbComp Bool)

theorem product (x y : β) (T : β → ProbComp Bool) :
    Sketch.accept (Twin.compare U T x y) =
      1/2 + delta (pure x) U T * delta (pure y) U T / 4 := by
  have h := delta_signed (pure y) U 0 (gate T (pure x >>= T)) (gate T (U >>= T))
  simp only [delta,gate_score,pow_zero] at h
  change score (pure y) (square (pure x) U T) - score U (square (pure x) U T) = _ at h
  unfold score at h
  rw [pure_bind] at h
  rw [Sketch.accept,Twin.compare,probOutput_true_signedChoice]
  unfold delta score
  linarith

def both (x y : β) := gate B (A x) y

theorem both_eq (x y : β) :
    Sketch.accept (both A B x y) = Sketch.accept (A x) * Sketch.accept (B y) := by
  simpa only [both,Sketch.accept,score,pure_bind] using gate_score (pure y) B (A x)

theorem point (x y : β) (hu : score U A = score U B) :
    Sketch.accept (Twin.compare U (signed 0 A B) x y) =
      1/2 + (Sketch.accept (both A A x y) - Sketch.accept (both A B x y) -
        Sketch.accept (both B A x y) + Sketch.accept (both B B x y)) / 16 := by
  rw [product,delta_signed,delta_signed]
  simp only [both_eq,delta,hu,pow_zero]
  simp only [score,pure_bind,Sketch.accept]
  ring

variable [Fintype α] (X Y : ProbComp α)

theorem expand (K : α → ProbComp Bool) :
    score X K = ∑ x, Pr[= x | X].toReal * Sketch.accept (K x) := by
  unfold score Sketch.accept
  rw [probOutput_bind_eq_sum_fintype, ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
  simp only [ENNReal.toReal_mul]

theorem total : ∑ x, Pr[= x | X].toReal = 1 := by
  have h : ∑' x, Pr[= x | X] = 1 := tsum_probOutput_eq_one' (by simp)
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun _ _ ↦ probOutput_ne_top),h,ENNReal.toReal_one]

variable (f g : α → β)

theorem four (hu : score U A = score U B) :
    score X (fun w ↦ Twin.compare U (signed 0 A B) (f w) (g w)) =
    1/2 + (score X (fun w ↦ both A A (f w) (g w)) - score X (fun w ↦ both A B (f w) (g w)) -
      score X (fun w ↦ both B A (f w) (g w)) + score X (fun w ↦ both B B (f w) (g w))) / 16 := by
  simp only [expand,point U A B _ _ hu, mul_add,mul_sub,← mul_div_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [← Finset.sum_mul,total]
  ring

theorem limit (hu : score U A = score U B) (b : ℝ)
    (h : ∀ L R : β → ProbComp Bool, (L = A ∨ L = B) → (R = A ∨ R = B) →
      |delta X Y (fun w ↦ both L R (f w) (g w))| ≤ b) :
    4 * |delta X Y (fun w ↦ Twin.compare U (signed 0 A B) (f w) (g w))| ≤ b := by
  have h₁ := abs_le.mp (h A A (.inl rfl) (.inl rfl))
  have h₂ := abs_le.mp (h A B (.inl rfl) (.inr rfl))
  have h₃ := abs_le.mp (h B A (.inr rfl) (.inl rfl))
  have h₄ := abs_le.mp (h B B (.inr rfl) (.inr rfl))
  unfold delta at *
  rw [four U A B X f g hu,four U A B Y f g hu,abs_eq_max_neg]
  rcases le_total (0:ℝ) (score X (fun w ↦ Twin.compare U (signed 0 A B) (f w) (g w)) -
    score Y (fun w ↦ Twin.compare U (signed 0 A B) (f w) (g w))) with hh | hh <;>
    rw [four U A B X f g hu,four U A B Y f g hu] at hh
  · rw [max_eq_left (by linarith only [hh])]
    linarith
  · rw [max_eq_right (by linarith only [hh])]
    linarith

omit [Fintype α] in
theorem mixture {ι : Type} [Fintype ι] (coins : ProbComp ι) (K : ι → α → ProbComp Bool)
    (b : ℝ) (h : ∀ i, 4 * |delta X Y (K i)| ≤ b) :
    4 * |delta X Y (fun x ↦ coins >>= fun i ↦ K i x)| ≤ b := by
  unfold delta score
  rw [probOutput_bind_bind_swap X,probOutput_bind_bind_swap Y]
  change 4 * |score coins (fun i ↦ X >>= K i) - score coins (fun i ↦ Y >>= K i)| ≤ _
  rw [expand,expand,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Finset.mul_sum]
  conv_rhs => rw [← one_mul b,← total coins,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed
