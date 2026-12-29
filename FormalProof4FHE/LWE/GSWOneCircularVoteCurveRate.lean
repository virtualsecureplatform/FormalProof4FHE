import FormalProof4FHE.LWE.GSWOneCircularTriangleShuffleConcentration

/-! # A quantitative majority curve for two centered scores -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VoteCurve

/-! ## Centered majority and its iterates -/

section

/-- The signed expectation of a majority of three independent copies. -/
noncomputable def swing (x : ℝ) := (3*x - x^3)/2

noncomputable def boosts : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => swing (boosts n x)

/-- Dither around the reference level m before repeated majorities. -/
noncomputable def curve (n : ℕ) (m p : ℝ) := (1 + boosts n (p - m))/2

theorem vote (n : ℕ) (m p : ℝ) :
    curve (n+1) m p = 3 * curve n m p ^ 2 - 2 * curve n m p ^ 3 := by
  unfold curve
  rw [boosts, swing]
  ring

theorem stay {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x ≤ swing x ∧ swing x ≤ 1 := by
  constructor
  · have := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu)) (show 0 ≤ 1+x by linarith)
    unfold swing
    linarith
  · have := mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 2+x by linarith)
    unfold swing
    linarith

theorem bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    x ≤ boosts n x ∧ boosts n x ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl,hu⟩
  | succ n ih =>
    obtain ⟨hl,hr⟩ := stay (hx.trans ih.1) ih.2
    exact ⟨ih.1.trans hl,hr⟩

theorem reflect (n : ℕ) (x : ℝ) : boosts n (-x) = -boosts n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [boosts, boosts, ih]; unfold swing; ring

theorem magnitude {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |boosts n x| = boosts n |x| := by
  have h := (abs_nonneg x).trans (bounds (abs_nonneg x) hx n).1
  rcases le_total 0 x with hpos|hneg
  · rw [abs_of_nonneg hpos] at h ⊢
    exact abs_of_nonneg h
  · rw [abs_of_nonpos hneg, reflect] at h ⊢
    exact abs_of_nonpos (neg_nonneg.mp h)

theorem step_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |swing x - swing y| ≤ 2 * |x-y| := by
  have hx' : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hy' : y^2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  have hz : |(3-(x^2+x*y+y^2))/2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
  rw [show swing x - swing y = (3-(x^2+x*y+y^2))/2 * (x-y) by unfold swing; ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

theorem iterate_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |boosts n x - boosts n y| ≤ 2^n * |x-y| := by
  induction n with
  | zero => simp [boosts]
  | succ n ih =>
    rw [boosts, boosts, pow_succ', mul_assoc]
    apply le_trans (step_lip (x := boosts n x) (y := boosts n y) _ _)
    · gcongr
    · rw [magnitude hx]
      exact (bounds (abs_nonneg x) hx n).2
    · rw [magnitude hy]
      exact (bounds (abs_nonneg y) hy n).2

theorem lip {m p q : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    |curve n m p - curve n m q| ≤ 2^n * |p-q| := by
  have h (x : ℝ) (h1 : x ∈ Set.Icc (0 : ℝ) 1) : |x-m| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h1.1,hm.2],by linarith [h1.2,hm.1]⟩
  have t := iterate_lip (h p hp) (h q hq) n
  rw [sub_sub_sub_cancel_right] at t
  rw [curve, curve, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg (boosts n (p-m)-boosts n (q-m))]

theorem separation {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    |curve n ((p+q)/2) p - curve n ((p+q)/2) q| = boosts n (|p-q|/2) := by
  have h : |(p-q)/2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
  rw [curve, curve, show p-(p+q)/2 = (p-q)/2 by ring,
    show q-(p+q)/2 = -((p-q)/2) by ring, reflect,
    show ∀ x : ℝ, (1+x)/2 - (1 + -x)/2 = x by intro x; ring, magnitude h,
    abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]

end

/-! ## Uniform accuracy for centered majority votes -/

section

theorem growth {x : ℝ} (ht : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    3/4 ≤ boosts n x ∨ (6/5)^n * x ≤ boosts n x := by
  induction n with
  | zero => right; simp [boosts]
  | succ n ih =>
    have hx := ht.trans (bounds ht hu n).1
    have hs := (stay hx (bounds ht hu n).2).1
    by_cases ha : 3/4 ≤ boosts n x
    · exact Or.inl (ha.trans hs)
    have hb := ih.resolve_left ha
    have hh : 6/5 * boosts n x ≤ swing (boosts n x) := by
      have hy : (boosts n x)^2 ≤ 9/16 := by nlinarith
      unfold swing
      linarith [mul_le_mul_of_nonneg_right hy hx]
    right
    rw [boosts, pow_succ', mul_assoc]
    exact le_trans (by gcongr) hh

theorem close {x : ℝ} (ht : 3/4 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    2 * (1 - boosts n x) ≤ (1/2 : ℝ) ^ (2^n) := by
  induction n with
  | zero => simp only [boosts, pow_zero, pow_one]; linarith
  | succ n ih =>
    have hx := (bounds (by linarith : 0 ≤ x) hu n).2
    rw [boosts, pow_succ, pow_mul]
    apply le_trans (b := (2 * (1 - boosts n x))^2)
    · have := mul_le_mul_of_nonneg_right (show 2 + boosts n x ≤ 4 by linarith)
        (sq_nonneg (1 - boosts n x))
      unfold swing
      linarith
    · have : 0 ≤ 2 * (1 - boosts n x) := by linarith
      gcongr

theorem split (x : ℝ) (n r : ℕ) : boosts (n+r) x = boosts r (boosts n x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← Nat.add_assoc, boosts, boosts, ih]

/-- A small initial separation or a small residual error after five rounds per bit. -/
theorem amplify {x : ℝ} (ht : 0 ≤ x) (hu : x ≤ 1) (z : ℕ) :
    x ≤ (1/2 : ℝ)^z ∨ 1 - boosts (5*z) x ≤ (1/2 : ℝ) ^ (2^z) := by
  rcases growth ht hu (4*z) with h|h
  · right
    rw [show 5*z = 4*z+z by omega, split]
    have hm := (bounds ht hu (4*z)).2
    have ha := close h hm z
    linarith [show (0:ℝ) ≤ (1/2) ^ (2^z) by positivity]
  · left
    rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm]
    apply le_trans _ (h.trans (bounds ht hu (4*z)).2)
    rw [pow_mul]
    gcongr
    norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.VoteCurve
