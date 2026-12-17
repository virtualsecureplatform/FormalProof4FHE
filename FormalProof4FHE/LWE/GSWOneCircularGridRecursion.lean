import FormalProof4FHE.LWE.GSWOneCircularLinesFamily

/-! # A positive recursion for the normalized square grid

After orienting the center positively, the kernel for h occupied labels
out of N is a probability. On consuming an occupied label the radius r
drops with probability r²/N. The population drops in either case. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.GridRecursion
open Extrapolate

noncomputable def average (r : ℕ) (f : ℕ → ℝ) := (-1:ℝ)^r * difference 1 r f

noncomputable def prob (r N h : ℕ) :=
  average r fun j ↦ ((N-j).choose h : ℝ) / N.choose h

private theorem ratio (r i : ℕ) (hi : i ≤ 2*r) :
    ((2*(r+1)).choose (i+1) : ℝ) *
      (((r+1:ℕ):ℝ)^2 - node 1 (r+1) (i+1)) * (Nat.centralBinom r:ℝ) =
    ((2*r).choose i : ℝ) * ((r+1:ℕ):ℝ)^2 * (Nat.centralBinom (r+1):ℝ) := by
  have hn : (((r+1:ℕ):ℝ)^2 - node 1 (r+1) (i+1)) =
      ((i+1:ℕ):ℝ) * ((2*r+1-i:ℕ):ℝ) := by
    rw [node_cast, Nat.cast_sub (by omega)]
    push_cast
    ring
  have he (j : ℕ) :
      ((2*(r+1)).choose (j+1)) * ((j+1)*(2*r+1-j)) =
      ((2*r).choose j) * ((2*r+1)*(2*r+2)) := by
    rw [show 2*(r+1) = 2*r+1+1 by omega, ← mul_assoc, ← Nat.add_one_mul_choose_eq,
      mul_assoc, ← Nat.choose_mul_succ_eq]
    ring
  have hc : ((2*(r+1)).choose (r+1)) * (r+1)^2 =
      ((2*r).choose r) * ((2*r+1)*(2*r+2)) := by
    simpa only [show 2*r+1-r = r+1 by omega, sq] using he r
  rw [hn]
  unfold Nat.centralBinom
  exact_mod_cast (show ((2*(r+1)).choose (i+1)) * ((i+1)*(2*r+1-i)) * (2*r).choose r =
      (2*r).choose i * (r+1)^2 * (2*(r+1)).choose (r+1) by
    rw [he, mul_assoc ((2*r).choose i) ((r+1)^2), mul_comm ((r+1)^2), hc]
    ring)

theorem lower (r : ℕ) (f : ℕ → ℝ) :
    average (r+1) (fun j ↦ (((r+1:ℕ):ℝ)^2 - j) * f j) =
      ((r+1:ℕ):ℝ)^2 * average r f := by
  let g := fun i ↦ Extrapolate.weight (r+1) i *
    ((((r+1:ℕ):ℝ)^2 - node 1 (r+1) i) * f (node 1 (r+1) i))
  have hs : ∑ i ∈ Finset.range (2*(r+1)+1), g i =
      ∑ i ∈ Finset.range (2*r+1), g (i+1) := by
    rw [Finset.sum_range_succ, show 2*(r+1) = 2*r+2 by omega, Finset.sum_range_succ' g (2*r+1)]
    have h₁ : g 0 = 0 := by simp [g, node]
    have h₂ : g (2*r+2) = 0 := by
      simp [g, node, show 2*r+2-(r+1) = r+1 by omega, Nat.sub_eq_zero_of_le
        (show r+1 ≤ 2*r+2 by omega)]
    rw [h₁, h₂, add_zero, add_zero]
  unfold average difference
  change (-1:ℝ)^(r+1) * ((∑ i ∈ Finset.range (2*(r+1)+1), g i) / (Nat.centralBinom (r+1):ℝ)) = _
  rw [hs, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h := ratio r i hi'
  have hn : node 1 (r+1) (i+1) = node 1 r i := by simp [node]
  rw [hn] at h
  have hc : (Nat.centralBinom r : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero r
  have hd : (Nat.centralBinom (r+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (r+1)
  unfold g Extrapolate.weight
  rw [hn, show 2*(r+1)-(i+1) = 2*r-i+1 by omega, pow_succ, pow_succ]
  field_simp
  linear_combination f (node 1 r i) * h


private theorem draw (N h j : ℕ) (hj : j ≤ N+1) (hh : h ≤ N) :
    ((N+1:ℕ):ℝ) * (((N+1-j).choose (h+1):ℝ) / (N+1).choose (h+1)) =
      (((N+1:ℕ):ℝ) - j) * (((N-j).choose h:ℝ) / N.choose h) := by
  rcases hj.eq_or_lt with hje | hjl
  · subst j
    simp
  have hj' : j ≤ N := by omega
  have ha : (N+1-j:ℕ) * (N-j).choose h = (N+1-j).choose (h+1) * (h+1) := by
    rw [show N+1-j = N-j+1 by omega]
    exact Nat.add_one_mul_choose_eq _ _
  have hc : (0:ℝ) < N.choose h := by exact_mod_cast Nat.choose_pos hh
  have hd : (0:ℝ) < (N+1).choose (h+1) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hh)
  rw [← Nat.cast_sub hj, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hd.ne' hc.ne']
  exact_mod_cast (show (N+1) * (N+1-j).choose (h+1) * N.choose h =
      (N+1-j) * (N-j).choose h * (N+1).choose (h+1) by
    rw [ha, mul_right_comm, Nat.add_one_mul_choose_eq N h]
    ring)

theorem recursion (r N h : ℕ) (hr : (r+1)^2 ≤ N+1) (hh : h ≤ N) :
    ((N+1:ℕ):ℝ) * prob (r+1) (N+1) (h+1) =
      (((N+1:ℕ):ℝ) - ((r+1:ℕ):ℝ)^2) * prob (r+1) N h +
        ((r+1:ℕ):ℝ)^2 * prob r N h := by
  unfold prob
  rw [← lower]
  unfold average difference
  simp only [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hj : node 1 (r+1) i ≤ N+1 := by
    by_cases h' : i = r+1
    · simp [h', node_center]
    exact (node_range (d := 1) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h').2.trans
      (by simpa using hr)
  linear_combination (-1:ℝ)^(r+1) * Extrapolate.weight (r+1) i * draw N h _ hj hh

theorem zero (N h : ℕ) (hh : h ≤ N) : prob 0 N h = 1 := by
  have hc : (N.choose h:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hh).ne'
  simp [prob, average, difference, Extrapolate.weight, node, Nat.centralBinom, hc]

theorem empty (r N : ℕ) : prob (r+1) N 0 = 0 := by
  have he := Extrapolate.annihilate (r := r+1) 1 (1 : Polynomial ℝ) (by simp)
  simpa [prob, average, difference] using congrArg
    (fun x : ℝ ↦ (-1:ℝ)^(r+1) * (x / (Nat.centralBinom (r+1):ℝ))) he


/-- The hold branch disappears at the boundary of the grid. -/
private theorem advance {r N h : ℕ} (hr : (r+1)^2 ≤ N+1) (hh : h ≤ N)
    (u v : ℝ) (ha : (r+1)^2 ≤ N → prob (r+1) N h ≤ u) (hb : prob r N h ≤ v) :
    ((N+1:ℕ):ℝ) * prob (r+1) (N+1) (h+1) ≤
      (((N+1:ℕ):ℝ) - ((r+1:ℕ):ℝ)^2) * u + ((r+1:ℕ):ℝ)^2 * v := by
  rw [recursion r N h hr hh]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rcases hr.eq_or_lt with he | hl
  · rw [show (((r+1:ℕ):ℝ)^2) = ((N+1:ℕ):ℝ) by exact_mod_cast he, sub_self, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (ha (Nat.le_of_lt_succ hl))
    (sub_nonneg.mpr (by exact_mod_cast hl.le))

theorem nonneg (r N h : ℕ) (hr : r^2 ≤ N) (hh : h ≤ N) : 0 ≤ prob r N h := by
  induction h generalizing r N with
  | zero =>
    cases r with
    | zero => rw [zero _ _ hh]; exact zero_le_one
    | succ r => rw [empty]
  | succ h ih =>
    cases N with
    | zero => omega
    | succ N =>
      cases r with
      | zero => rw [zero _ _ hh]; exact zero_le_one
      | succ r =>
        apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < ((N+1:ℕ):ℝ))
        rw [recursion r N h hr (by omega)]
        refine add_nonneg ?_ (mul_nonneg (sq_nonneg _) (ih r N (by nlinarith [Nat.zero_le r]) (by omega)))
        rcases hr.eq_or_lt with he | hl
        · rw [show (((r+1:ℕ):ℝ)^2) = ((N+1:ℕ):ℝ) by exact_mod_cast he, sub_self, zero_mul]
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.le))
          (ih _ N (by omega) (by omega))

theorem increasing (r N h j : ℕ) (hr : r^2 ≤ N) (hj : h ≤ j) (hn : j ≤ N) :
    prob r N h ≤ prob r N j := by
  induction h generalizing r N j with
  | zero =>
    cases r with
    | zero => rw [zero _ _ (Nat.zero_le _), zero _ _ hn]
    | succ r => rw [empty]; exact nonneg _ _ _ hr hn
  | succ h ih =>
    cases N with
    | zero => omega
    | succ N =>
      cases j with
      | zero => omega
      | succ j =>
        cases r with
        | zero => rw [zero _ _ (hj.trans hn), zero _ _ hn]
        | succ r =>
          apply le_of_mul_le_mul_left _ (by positivity : 0 < ((N+1:ℕ):ℝ))
          rw [recursion r N j hr (by omega)]
          exact advance hr (by omega) _ _ (fun h' ↦ ih _ _ _ h' (by omega) (by omega))
            (ih _ _ _ (by nlinarith [Nat.zero_le r]) (by omega) (by omega))

/-- Count the successes required in the last s stages. At most s²
labels can make progress during each one of these stages. -/
theorem binomial (s B : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : (s:ℝ)^2 ≤ B * u)
    (r N h : ℕ) (hr : r^2 ≤ N) (hh : h+B ≤ N) :
    prob r N h ≤ (h.choose (min r s):ℝ) * u^(min r s) := by
  induction h generalizing r N with
  | zero =>
    cases r with
    | zero => simp [zero]
    | succ r => rw [empty]; positivity
  | succ h ih =>
    cases N with
    | zero => omega
    | succ N =>
      cases r with
      | zero => simp [zero, show h+1 ≤ N+1 by omega]
      | succ r =>
        have hx := advance (h := h) hr (by omega) _ _
          (fun h' ↦ ih _ _ h' (by omega)) (ih r N (by nlinarith [Nat.zero_le r]) (by omega))
        apply le_of_mul_le_mul_left _ (by positivity : 0 < ((N+1:ℕ):ℝ))
        refine hx.trans ?_
        by_cases hl : s ≤ r
        · rw [min_eq_right hl, min_eq_right (hl.trans (Nat.le_succ _))]
          refine le_trans (le_of_eq (show _ = ((N+1:ℕ):ℝ) * ((h.choose s:ℝ) * u^s) by ring)) ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_succ h s) (by positivity)) (by positivity)
        rw [min_eq_left (by omega : r+1 ≤ s), min_eq_left (by omega : r ≤ s),
          Nat.choose_succ_succ, Nat.cast_add (h.choose r)]
        have hy : ((r+1:ℕ):ℝ)^2 ≤ ((N+1:ℕ):ℝ) * u :=
          (show ((r+1:ℕ):ℝ)^2 ≤ (s:ℝ)^2 by exact_mod_cast Nat.pow_le_pow_left (by omega : r+1 ≤ s) 2).trans
            (hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show B ≤ N+1 by omega)) hu))
        rw [pow_succ u r]
        nlinarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ (h.choose r:ℝ)*u^r by positivity),
          show 0 ≤ ((r+1:ℕ):ℝ)^2 * (h.choose (r+1):ℝ) * u^r * u by positivity]


theorem attenuation (r N h t : ℕ) (ht : 0 < t) (hr : r^2 ≤ N)
    (hs : 2*t ≤ r) (hh : 13*h*t ≤ N) : prob r N h ≤ (1/2:ℝ)^(2*t) := by
  have hB : 12*h*t ≤ N-h := by
    have hh' : 12*h*t + h ≤ N := by nlinarith [Nat.le_mul_of_pos_right h ht]
    omega
  have hn : h ≤ N := by nlinarith [Nat.le_mul_of_pos_right h ht]
  have hp : 0 < N-h := by
    by_cases hz : h = 0
    · subst h
      simp only [Nat.sub_zero]
      exact lt_of_lt_of_le (by have : 0 < r := by omega
                               positivity) hr
    exact lt_of_lt_of_le (by positivity) hB
  let u := ((2*t:ℕ):ℝ)^2 / ((N-h:ℕ):ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have he := binomial (2*t) (N-h) u hu
    (by unfold u; rw [mul_div_cancel₀ _ (by positivity)]) r N h hr (by omega)
  rw [min_eq_right hs] at he
  refine he.trans ?_
  have hc := Internal.Shuffle.scaled_choose h t ((h:ℝ)/((2*t:ℕ):ℝ)) (by positivity)
    (by rw [div_mul_cancel₀ _ (by positivity)])
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hu (2*t))).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold u
  have hx : 12*(h:ℝ)*t ≤ ((N-h:ℕ):ℝ) := by exact_mod_cast hB
  push_cast only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  nlinarith

end FormalProof4FHE.LWE.GSWOneCircular.GridRecursion
