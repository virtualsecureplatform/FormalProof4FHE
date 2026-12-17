import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleGrid

/-! # Removing both axes from the two-variable extrapolation test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
open Interaction Extrapolate Sides

variable {m : ℕ} (r : ℕ)

theorem line_const (hr : 0 < r) (c : ℝ) : line r (fun _ ↦ c) = 0 := by
  have h := annihilate (r := r) 1 (Polynomial.C c) (by simpa using hr)
  simpa [line] using congrArg (fun x : ℝ ↦ x / (Nat.centralBinom r : ℝ)) h

theorem flat (c : ℝ) {j : ℕ} (hj : j ≤ m) :
    mean (fun _ : Groups m ↦ c) j = c := by
  have h : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  simp [mean, Interaction.count, mul_div_cancel_left₀ _ h]

theorem fits_node (hn : r^2 ≤ m) (i : ℕ) (hi : i ≤ 2*r) : node 1 r i ≤ m := by
  by_cases h : i = r
  · simp [h,node_center]
  exact (node_range hi h).2.trans (by simpa using hn)

variable {α : Type} (X Y : ProbComp α) (F : Groups m → Groups m → ℝ) (c : ℝ)
  (T : Groups m → Groups m → α → ProbComp Bool)

def point (i j : ℕ) : α → ProbComp Bool :=
  if i = r ∨ j = r then fun _ ↦ pure false
  else if hi : node 1 r i ≤ m then
    if hj : node 1 r j ≤ m then uniformTest (fun S ↦ uniformTest (T S) _ hj) _ hi
    else fun _ ↦ pure false
  else fun _ ↦ pure false

noncomputable def adjusted (i j : ℕ) :=
  (1/2:ℝ) * (layers 1 r F i j - (if i = r then c else 0) - (if j = r then c else 0))

theorem point_eq (hn : r^2 ≤ m) (hl : ∀ V, F ∅ V = c) (hr : ∀ U, F U ∅ = c)
    (ht : ∀ U V, U.Nonempty → V.Nonempty → delta X Y (T U V) = (1/2:ℝ) * F U V)
    (i : ℕ) (hi : i ≤ 2*r) (j : ℕ) (hj : j ≤ 2*r) :
    delta X Y (point r T i j) = adjusted r F c i j -
      if i = r ∧ j = r then adjusted r F c r r else 0 := by
  have hi' := fits_node r hn i hi
  have hj' := fits_node r hn j hj
  by_cases le : i = r
  · subst i
    have he : layers 1 r F r j = c := by
      simp only [layers, node_center, mean, layer, Finset.powersetCard_zero,
        Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, div_one]
      simp_rw [hl]
      exact flat c hj'
    by_cases re : j = r
    · subst j; simp [point,delta,score]
    simp [point,delta,score,adjusted,he,re]
  by_cases re : j = r
  · subst j
    have he : layers 1 r F i r = c := by
      have hu (U) : mean (F U) (node 1 r r) = c := by simp [mean,layer,node_center,hr]
      simp only [layers,hu]
      exact flat c hi'
    simp [point,delta,score,adjusted,he,le]
  rw [point, ite_eq_right (by simp [le,re]), dite_eq_left hi', dite_eq_left hj',
    uniform_delta,adjusted,ite_eq_right le,ite_eq_right re,ite_eq_right (by simp [le]), layers]
  simp only [sub_zero,mean,← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [uniform_delta,mean]
  congr 1
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  exact ht U V (Finset.card_pos.mp ((node_range hi le).1.trans_eq
    (Finset.mem_powersetCard.mp hU).2.symm)) (Finset.card_pos.mp ((node_range hj re).1.trans_eq
    (Finset.mem_powersetCard.mp hV).2.symm))

theorem grid_eq (hn : r^2 ≤ m) (hr : 0 < r) (hl : ∀ V, F ∅ V = c) (hv : ∀ U, F U ∅ = c)
    (ht : ∀ U V, U.Nonempty → V.Nonempty → delta X Y (T U V) = (1/2:ℝ) * F U V) :
    2 * (factor r : ℝ)^2 * delta X Y (runGrid r (point r T)) =
      Sides.residual 1 r F + c := by
  have he : layers 1 r F r r = c := by simp [layers,node_center,mean,layer,hl]
  rw [mul_assoc, grid_delta r X Y _ _ (point_eq r X Y F c T hn hl hv ht)]
  unfold adjusted
  simp only [line_mul, line_sub, line_const r hr, he, ite_true, Sides.residual]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
