import FormalProof4FHE.LWE.GSWOneCircularLinesDecay

/-! # A square grid with a bounded sum of absolute weights

Insert the extra node one before applying the ordinary grid on 4i².
The new denominators 4i²−1 give a telescoping bound. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Extra
open Extrapolate Polynomial

def reach (r : ℕ) := 4*r^2+1

noncomputable def grid (r : ℕ) (f : ℕ → ℝ) :=
  (-1:ℝ)^r * difference 4 r (fun j ↦ (f j - f 1) / (1 - (j:ℝ)))

theorem fits (r i : ℕ) (hi : i ≤ 2*r) : node 4 r i ≤ reach r := by
  by_cases h : i = r
  · simp [h,node_center]
  exact (node_range hi h).2.trans (Nat.le_succ _)

theorem distinct (r i : ℕ) (hi : i ≤ 2*r) : (1:ℝ) - node 4 r i ≠ 0 := by
  by_cases h : i = r
  · simp [h,node_center]
  have hu : (4:ℝ) ≤ node 4 r i := by exact_mod_cast (node_range (d := 4) hi h).1
  linarith

private theorem sides (r : ℕ) :
    (∑ i ∈ Finset.range (2*r+1), (1:ℝ) / |1 - (node 4 r i:ℝ)|) ≤ 2 := by
  let a := fun i ↦ (1:ℝ) / |1 - (node 4 r i:ℝ)|
  let b := fun i : ℕ ↦ (1:ℝ) / (2*i+1)
  have he (j : ℕ) :
      (1:ℝ) / |1 - 4 * ((j:ℝ)+1)^2| = (b j - b (j+1))/2 := by
    rw [abs_of_neg (by nlinarith [Nat.cast_nonneg (α := ℝ) j] :
      (1:ℝ) - 4*((j:ℝ)+1)^2 < 0)]
    unfold b
    push_cast
    have hp : -(1 - 4 * ((j:ℝ)+1)^2) > 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    rw [div_eq_iff hp.ne']
    field_simp
    ring
  have hl : ∑ i ∈ Finset.range r, a i = (b 0 - b r)/2 := by
    rw [← Finset.sum_range_reflect a r, ← Finset.sum_range_sub' b r, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hx := Finset.mem_range.mp hi
    unfold a node
    rw [show r-1-i-r+(r-(r-1-i)) = i+1 by omega]
    push_cast
    exact he i
  have hr : ∑ i ∈ Finset.range r, a (r+1+i) = (b 0 - b r)/2 := by
    rw [← Finset.sum_range_sub' b r, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold a node
    rw [show r+1+i-r+(r-(r+1+i)) = i+1 by omega]
    push_cast
    exact he i
  change ∑ i ∈ Finset.range (2*r+1), a i ≤ 2
  rw [show 2*r+1 = r+1+r by omega, Finset.sum_range_add, Finset.sum_range_succ a r, hl, hr]
  have ha : a r = 1 := by simp [a,node_center]
  have hb : b 0 = 1 := by simp [b]
  linarith [show 0 ≤ b r by unfold b; positivity]

theorem bound (r : ℕ) (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ i ≤ reach r, |f i| ≤ B) : |grid r f| ≤ 4*B := by
  have hc : (0:ℝ) < Nat.centralBinom r := by exact_mod_cast Nat.centralBinom_pos r
  rw [grid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, difference, abs_div,
    abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i ↦ (1:ℝ) / |1 - (node 4 r i:ℝ)| *
    ((Nat.centralBinom r:ℝ) * (2*B))) (fun i hi ↦ ?_)).trans ?_
  · rw [abs_mul, weight_abs, abs_div, ← mul_div_assoc, div_mul_eq_mul_div, one_mul]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    refine mul_le_mul (by exact_mod_cast Nat.choose_le_centralBinom i r) ?_
      (abs_nonneg _) hc.le
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf _ (fits _ _ (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)))) (hf 1 (by unfold reach; omega)))
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sides r) (by positivity :
    (0:ℝ) ≤ Nat.centralBinom r * (2*B))).trans (by linarith)

theorem spike (r : ℕ) (a : ℝ) : grid r (fun i ↦ if i = 0 then a else 0) = a := by
  have he (i : ℕ) (hi : i ≤ 2*r) :
      ((if node 4 r i = 0 then a else 0) - (if 1 = (0:ℕ) then a else 0)) /
      (1 - (node 4 r i:ℝ)) = if i = r then a else 0 := by
    by_cases h : i = r
    · simp [h,node_center]
    have hh : node 4 r i ≠ 0 := Nat.ne_of_gt ((by decide : 0 < 4).trans_le (node_range hi h).1)
    simp [hh,h]
  unfold grid
  rw [show difference 4 r _ = Sides.line r (fun i ↦ if i = r then a else 0) from
    Sides.line_congr r he, Sides.center, ← mul_assoc, ← mul_pow]
  simp


theorem grid_sub (r : ℕ) (f g : ℕ → ℝ) :
    grid r (fun j ↦ f j - g j) = grid r f - grid r g := by
  have he (j : ℕ) : f j - g j - (f 1 - g 1) = f j - f 1 - (g j - g 1) := by ring
  simp only [grid, difference, he, sub_div, mul_sub, Finset.sum_sub_distrib]

theorem power (r j : ℕ) (hj : j ≤ r) : grid r (fun i ↦ (i:ℝ)^j) = 0 := by
  induction j with
  | zero => simp [grid,difference]
  | succ j ih =>
    have hp := annihilate 4 ((X:ℝ[X])^j) (by simpa using hj : _ < r)
    have hx : difference 4 r (fun i ↦ (i:ℝ)^j) = 0 := by
      simp only [eval_pow, eval_X] at hp
      rw [difference, hp, zero_div]
    have he : grid r (fun i ↦ (i:ℝ)^(j+1)) =
        grid r (fun i ↦ (i:ℝ)^j) - (-1:ℝ)^r * difference 4 r (fun i ↦ (i:ℝ)^j) := by
      unfold grid difference
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hh := distinct r i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      rw [← mul_sub]
      simp only [Nat.cast_one, one_pow, pow_succ]
      field_simp
      ring
    rw [he, hx, ih (by omega), mul_zero, sub_zero]

noncomputable def sweep (r : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | t+1, f => grid r (fun i ↦ sweep r t (fun j ↦ f (i+j)))

theorem amplitude (r t : ℕ) (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ j ≤ t * reach r, |f j| ≤ B) : |sweep r t f| ≤ 4^t * B := by
  induction t generalizing f with
  | zero => simpa [sweep] using hf 0 (Nat.zero_le _)
  | succ t ih =>
    rw [sweep, pow_succ', mul_assoc]
    refine bound r _ _ (by positivity) fun i hi ↦ ih _ (fun j hj ↦ hf _ ?_)
    rw [Nat.succ_mul]
    omega

theorem origin (r t : ℕ) (a : ℝ) :
    sweep r t (fun j ↦ if j = 0 then a else 0) = a := by
  induction t with
  | zero => simp [sweep]
  | succ t ih =>
    have he (i : ℕ) : sweep r t (fun j ↦ if i+j = 0 then a else 0) =
        if i = 0 then a else 0 := by
      by_cases h : i = 0
      · simpa [h] using ih
      have hx := amplitude r t (fun _ ↦ 0) 0 le_rfl (by simp)
      simpa [h] using hx
    rw [sweep]
    simp_rw [he]
    exact spike r a

theorem sub (r t : ℕ) (f g : ℕ → ℝ) :
    sweep r t (fun i ↦ f i - g i) = sweep r t f - sweep r t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [sweep, sweep, sweep, ← grid_sub]
    exact congrArg _ (funext fun i ↦ ih (fun j ↦ f (i+j)) (fun j ↦ g (i+j)))

theorem weighted {α : Type} (s : Finset α) (r t : ℕ) (w : α → ℝ) (F : α → ℕ → ℝ) :
    sweep r t (fun j ↦ ∑ i ∈ s, w i * F i j) = ∑ i ∈ s, w i * sweep r t (F i) := by
  induction t generalizing F with
  | zero => rfl
  | succ t ih =>
    rw [sweep]
    have he (j : ℕ) := ih (fun i l ↦ F i (j+l))
    simp only [he, sweep, grid, difference, ← Finset.sum_sub_distrib, Finset.sum_div,
      Finset.mul_sum, ← mul_sub, mul_div_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring


theorem vanish (r t d : ℕ) (hd : d < t*(r+1)) : sweep r t (fun i ↦ (i:ℝ)^d) = 0 := by
  induction t generalizing d with
  | zero => simp at hd
  | succ t ih =>
    rw [sweep]
    let c := fun j ↦ (d.choose j:ℝ) * sweep r t (fun i ↦ (i:ℝ)^(d-j))
    have he (i : ℕ) : sweep r t (fun x ↦ ((i+x:ℕ):ℝ)^d) =
        ∑ j ∈ Finset.range (d+1), c j * (i:ℝ)^j := by
      have hx (x : ℕ) : ((i+x:ℕ):ℝ)^d =
          ∑ j ∈ Finset.range (d+1), ((d.choose j:ℝ) * (i:ℝ)^j) * (x:ℝ)^(d-j) := by
        rw [Nat.cast_add, add_pow]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hx]
      rw [weighted _ _ _ _ (fun j x ↦ (x:ℝ)^(d-j))]
      exact Finset.sum_congr rfl fun j _ ↦ by unfold c; ring
    simp_rw [he]
    have hh := weighted (Finset.range (d+1)) r 1 c (fun j i ↦ (i:ℝ)^j)
    simp only [sweep, add_zero] at hh
    rw [hh]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    by_cases h : j ≤ r
    · rw [power r j h, mul_zero]
    have hj' := Finset.mem_range.mp hj
    rw [Nat.succ_mul] at hd
    unfold c
    rw [ih _ (by omega), mul_zero, zero_mul]

theorem polynomial (r t : ℕ) (P : ℝ[X]) (hp : P.natDegree < t*(r+1)) :
    sweep r t (fun i ↦ P.eval (i:ℝ)) = 0 := by
  simp_rw [eval_eq_sum_range]
  rw [weighted _ _ _ _ (fun j i ↦ (i:ℝ)^j)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [vanish r t j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hp), mul_zero]

open Interaction

theorem kill {N : ℕ} (r t : ℕ) (hn : t*reach r ≤ N) (U : Groups N)
    (hu : U.card < t*(r+1)) : sweep r t (mean (Sides.avoid U)) = 0 := by
  let P := (Interaction.basis U).comp (C (N:ℝ) - X)
  have hp : P.natDegree < t*(r+1) := by
    have hl : (C (N:ℝ) - X).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (by simp)
    unfold P
    rw [natDegree_comp]
    exact (Nat.mul_le_mul (degree_basis U) hl).trans_lt (by simpa using hu)
  have he := amplitude r t (fun j ↦ mean (Sides.avoid U) j - P.eval (j:ℝ)) 0 le_rfl (by
    intro j hj
    rw [Sides.avoid_mean U j (hj.trans hn), ← eval_basis U _ (Nat.sub_le _ _),
      Nat.cast_sub (hj.trans hn)]
    simp [P, eval_comp])
  simpa only [sub, polynomial _ _ _ hp, sub_zero, mul_zero, abs_nonpos_iff] using he

end FormalProof4FHE.LWE.GSWOneCircular.Extra
