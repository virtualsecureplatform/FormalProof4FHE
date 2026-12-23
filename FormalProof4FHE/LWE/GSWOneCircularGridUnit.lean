import FormalProof4FHE.LWE.GSWOneCircularShuffleLinearFamily

/-! # Cancellation within a square-spaced grid

The normalized alternating sum of a nonnegative decreasing response is
bounded by its value at zero. This controls even the densest interactions.
-/

namespace FormalProof4FHE.LWE.GSWOneCircular.Extrapolate

private theorem prefix_bound (a : ℕ → ℝ) (r : ℕ)
    (ha : ∀ i ≤ r, 0 ≤ a i) (hm : ∀ i < r, a i ≤ a (i+1))
    (j : ℕ) (hj : j ≤ r) :
    0 ≤ (-1:ℝ)^j * (∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * a i) ∧
    (-1:ℝ)^j * (∑ i ∈ Finset.range (j+1), (-1:ℝ)^i * a i) ≤ a j := by
  induction j with
  | zero => simp [ha 0 hj]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have he : (-1:ℝ)^(j+1) * (-1:ℝ)^(j+1) = 1 := by rw [← mul_pow]; simp
    rw [Finset.sum_range_succ _ (j+1), mul_add, ← mul_assoc _ _ (a _), he, one_mul, pow_succ]
    constructor <;> linarith [hm j hj]

theorem decreasing_bound (m r : ℕ) (f : ℕ → ℝ) (hp : ∀ j, 0 ≤ f j) (hf : Antitone f) :
    |difference m r f| ≤ f 0 := by
  let a := fun i ↦ ((2*r).choose i : ℝ) * f (node m r i)
  let g := fun i ↦ (-1:ℝ)^i * a i
  have hm (i : ℕ) (hi : i < r) : a i ≤ a (i+1) := by
    have hh : i < 2*r / 2 := by omega
    refine mul_le_mul (by exact_mod_cast Nat.choose_le_succ_of_lt_half_left hh)
      (hf ?_) (hp _) (by positivity)
    unfold node
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have he (i : ℕ) (hi : i ≤ 2*r) : (-1:ℝ)^(2*r-i) = (-1:ℝ)^i := by
    have h : (-1:ℝ)^(2*r-i) * (-1:ℝ)^i = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hi, pow_mul]; simp
    exact mul_right_cancel₀ (by simp : (-1:ℝ)^i ≠ 0) (by rw [h, ← mul_pow]; simp)
  have hs : (∑ i ∈ Finset.range (2*r+1), weight r i * f (node m r i)) =
      2 * (∑ i ∈ Finset.range (r+1), g i) - g r := by
    trans ∑ i ∈ Finset.range (2*r+1), g i
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [weight, he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_assoc]
    rw [show 2*r+1 = r+1+r by omega, Finset.sum_range_add]
    have h : (∑ i ∈ Finset.range r, g (r+1+i)) = ∑ i ∈ Finset.range r, g i := by
      rw [← Finset.sum_range_reflect g r]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hj : r+1+i ≤ 2*r := by omega
      rw [show r-1-i = 2*r-(r+1+i) by omega]
      unfold g a
      rw [he _ hj, Nat.choose_symm hj]
      congr 2
      unfold node
      rw [show r+1+i-r+(r-(r+1+i)) = 2*r-(r+1+i)-r+(r-(2*r-(r+1+i))) by omega]
    rw [h, Finset.sum_range_succ g r]
    ring
  have hc : 0 < (Nat.centralBinom r : ℝ) := by exact_mod_cast Nat.centralBinom_pos r
  obtain ⟨hl,hu⟩ := prefix_bound a r (fun i _ ↦ mul_nonneg (by positivity) (hp _)) hm r le_rfl
  change 0 ≤ (-1:ℝ)^r * (∑ i ∈ Finset.range (r+1), g i) at hl
  change (-1:ℝ)^r * (∑ i ∈ Finset.range (r+1), g i) ≤ a r at hu
  have hg : (-1:ℝ)^r * g r = a r := by unfold g; rw [← mul_assoc, ← mul_pow]; simp
  have ha : f 0 * (Nat.centralBinom r : ℝ) = a r := by
    simp [a, node_center, Nat.centralBinom, mul_comm]
  rw [difference, hs, abs_div, abs_of_pos hc, div_le_iff₀ hc, ha]
  have hh : |(-1:ℝ)^r| = 1 := by simp [abs_pow]
  rw [← one_mul |(_ : ℝ)|, ← hh, ← abs_mul, abs_le]
  constructor <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.Extrapolate

namespace FormalProof4FHE.LWE.GSWOneCircular
open Interaction

theorem Sides.kernel_unit (m r d h : ℕ) : |Sides.kernel m r d h| ≤ 1 := by
  refine (Extrapolate.decreasing_bound m r _ (fun _ ↦ by positivity) ?_).trans ?_
  · intro i j hij
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_choose h (Nat.sub_le_sub_left hij d)) (by positivity)
  simp only [Nat.sub_zero]
  exact div_self_le_one _

namespace Internal.Shuffle

variable {d : ℕ} (b m r : ℕ)
local notation "Rows" => Groups (d.choose 2)

theorem weight_cap (A : Rows) (hb : 0 < b) (hm : 0 < m)
    (hn : 1*r^2 ≤ b) (hd : b*m + 4*r ≤ d) :
    |weight b m r A| ≤ cap b r A := by
  have he (t : Layouts d b m) : |product b m r A t| ≤ 1 := by
    rw [product, abs_mul, Sides.kernel_eq 1 r hn, Sides.kernel_eq 1 r hn]
    exact (mul_le_mul_of_nonneg_right (Sides.kernel_unit _ _ _ _) (abs_nonneg _)).trans
      (by rw [one_mul]; exact Sides.kernel_unit _ _ _ _)
  refine le_trans ?_ (fraction_le b m r A hb hm hd)
  rw [weight, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := survivorsAt b m r A) (fun t _ ↦ he t)

/-- Finite summation by parts. The hypothesis bounds signed totals only at
attained levels. No bound on the sum of absolute coefficients is needed. -/
theorem level_bound {α : Type} (s : Finset α) (f w : α → ℝ) (lo hi B : ℝ)
    (hb : 0 ≤ B) (hl : lo ≤ hi) (hw : ∀ i ∈ s, lo ≤ w i ∧ w i ≤ hi)
    (ht : ∀ i ∈ s, |∑ j ∈ s with w i ≤ w j, f j| ≤ B) :
    |∑ i ∈ s, f i * (w i - lo)| ≤ B * (hi - lo) := by
  classical
  induction s using Finset.strongInductionOn generalizing lo with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty, abs_zero]
      exact mul_nonneg hb (sub_nonneg.mpr hl)
    obtain ⟨i,hi',hmin⟩ := s.exists_min_image w h
    let t := s.filter fun j ↦ w i < w j
    have hs : t ⊂ s := ⟨Finset.filter_subset _ _, fun he ↦
      (lt_irrefl _ (Finset.mem_filter.mp (he hi')).2)⟩
    have hh := ih t hs (w i) (hw i hi').2
      (fun j hj ↦ ⟨(Finset.mem_filter.mp hj).2.le, (hw j (hs.1 hj)).2⟩) (by
        intro j hj
        have he : t.filter (fun u ↦ w j ≤ w u) = s.filter (fun u ↦ w j ≤ w u) := by
          ext u
          simp only [t, Finset.mem_filter]
          exact ⟨fun e ↦ ⟨e.1.1,e.2⟩, fun e ↦ ⟨⟨e.1,
            lt_of_lt_of_le (Finset.mem_filter.mp hj).2 e.2⟩,e.2⟩⟩
        rw [he]
        exact ht j (hs.1 hj))
    have hm := ht i hi'
    rw [Finset.filter_true_of_mem hmin] at hm
    have he : (∑ j ∈ s, f j * (w j - lo)) =
        (∑ j ∈ t, f j * (w j - w i)) + (∑ j ∈ s, f j) * (w i - lo) := by
      unfold t
      rw [Finset.sum_filter,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split
      · ring
      · rw [le_antisymm (le_of_not_gt ‹_›) (hmin j hj)]; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw i hi').1)]
    linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hw i hi').1)]


noncomputable def band (d m r : ℕ) (small : Bool) :=
  Finset.univ.filter fun A : Groups (d.choose 2) ↦
    (if small then 3*A.card ≤ r^3 else r^3 < 3*A.card) ∧ weight (r^2) m r A ≠ 0

noncomputable def level (small : Bool) (f : Rows → ℝ) (A : Rows) :=
  ∑ U ∈ band d m r small with |weight (r^2) m r A| ≤ |weight (r^2) m r U|, f U

theorem by_levels (f : Rows → ℝ) (j : ℕ) (hj : 0 < j)
    (hr : 0 < r) (hm : 0 < m) (hd : r^2*m + 4*r ≤ d)
    (B : Bool → ℝ) (hb : ∀ z, 0 ≤ B z)
    (ht : ∀ z, ∀ A ∈ band d m r z, |level m r z f A| ≤ B z) :
    |moment (r^2) m r (2*j) f| ≤ B true * ((1/2:ℝ)^(2*r))^(2*j) + B false := by
  let w := fun A : Rows ↦ |weight (r^2) m r A|^(2*j)
  let P := fun A : Rows ↦ 3*A.card ≤ r^3
  have he (z : Bool) (u : ℝ) (hu : 0 ≤ u)
      (hw : ∀ A ∈ band d m r z, |weight (r^2) m r A| ≤ u) :
      |∑ A ∈ Finset.univ.filter (fun A : Rows ↦ if z then P A else ¬P A),
          f A * weight (r^2) m r A ^ (2*j)| ≤ B z * u^(2*j) := by
    have h := level_bound (band d m r z) f w 0 (u^(2*j)) (B z) (hb z) (by positivity)
      (fun A ha ↦ ⟨by unfold w; positivity, pow_le_pow_left₀ (abs_nonneg _) (hw A ha) _⟩)
      (fun A ha ↦ by
        simp only [w, pow_le_pow_iff_left₀ (abs_nonneg (_ : ℝ)) (abs_nonneg (_ : ℝ))
          (by omega : 2*j ≠ 0)]
        exact ht z A ha)
    simp only [sub_zero, w, Even.pow_abs (even_two_mul j)] at h
    refine le_trans (le_of_eq (congrArg abs ?_)) h
    rw [Finset.sum_filter, band, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hx : weight (r^2) m r A = 0
    · simp [hx, zero_pow (by omega : 2*j ≠ 0)]
    simp [P, hx]
  rw [moment, ← Finset.sum_filter_add_sum_filter_not _ P]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact he true _ (by positivity) fun A ha ↦
      (weight_cap _ _ _ A (by positivity) hm (by simp) hd).trans
        (sparse_cap r A hr (by simpa using (Finset.mem_filter.mp ha).2.1))
  · simpa using he false 1 zero_le_one (fun A _ ↦
      (weight_cap _ _ _ A (by positivity) hm (by simp) hd).trans (min_le_left _ _))


open scoped FormalProof4FHE ENNReal
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem circular_of_levels (D : ∀ k, ViewObserver k) (j : ℕ) (hj : 0 < j)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ i < 2*j, negligible (fun k ↦ ENNReal.ofReal (cost D i k)))
    (B : ℕ → ℝ) (hb : ∀ k, 0 ≤ B k) (hn : negligible (fun k ↦ ENNReal.ofReal (B k)))
    (ht : ∀ᶠ k in Filter.atTop, ∀ z,
      ∀ A ∈ band (dimension k) (sourceDimension k) (scale k) z,
        |level (sourceDimension k) (scale k) z (Interaction.coeff (Color.profile D k)) A| ≤
          if z then (2:ℝ)^(3*scale k*j) else B k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_power D (2*j) hz hc]
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hn)
  filter_upwards [ht, Filter.eventually_ge_atTop 1] with k ht' hk
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < sourceDimension k := pow_pos (scale_pos k) _
  refine (by_levels (sourceDimension k) (scale k) (Interaction.coeff (Color.profile D k))
    j hj (scale_pos k) hm (space k hk)
    (fun z ↦ if z then (2:ℝ)^(3*scale k*j) else B k)
    (fun z ↦ by split; · positivity
                · exact hb k) ht').trans ?_
  simp only [ite_true, Bool.false_eq_true, ite_false, add_le_add_iff_right]
  rw [← pow_mul, show 2*scale k*(2*j) = 3*scale k*j + scale k*j by ring,
    pow_add, ← mul_assoc, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hj))

end Internal.Shuffle
end FormalProof4FHE.LWE.GSWOneCircular
