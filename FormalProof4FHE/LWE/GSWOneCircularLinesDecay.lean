import FormalProof4FHE.LWE.GSWOneCircularGridRecursion
import FormalProof4FHE.LWE.GSWOneCircularLinesPath

/-! # Exponential suppression through a growing range of line counts -/

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Lines
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters GridRecursion

def occupied (k : ℕ) (A : Rows k) := (hit k A).card

theorem capacity (k : ℕ) (A : Rows k) : occupied k A ≤ prime k ^ 2 := by
  simpa [occupied] using Finset.card_le_univ (hit k A)

theorem weight_eq (k : ℕ) (A : Rows k) :
    weight k A = (prob (prime k) (prime k ^ 2) (occupied k A))^2 := by
  rw [weight, Sides.kernel_eq 1 (prime k) (by simp)]
  unfold prob average occupied Sides.kernel
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem ordered (k : ℕ) (A B : Rows k) (h : occupied k A ≤ occupied k B) :
    weight k A ≤ weight k B := by
  rw [weight_eq, weight_eq]
  exact pow_le_pow_left₀ (nonneg _ _ _ le_rfl (capacity k A))
    (increasing _ _ _ _ le_rfl h (capacity k B)) _

theorem suppressed (k t : ℕ) (A : Rows k) (ht : 0 < t) (hr : 2*t ≤ prime k)
    (ha : 13 * occupied k A * t ≤ prime k ^ 2) :
    weight k A ≤ (1/2:ℝ)^(4*t) := by
  rw [weight_eq, show 4*t = 2*t*2 by ring, pow_mul]
  exact pow_le_pow_left₀ (nonneg _ _ _ le_rfl (capacity k A))
    (attenuation _ _ _ _ ht le_rfl hr ha) _

theorem through_quartic (k : ℕ) (hk : 1 ≤ k) (A : Rows k)
    (ha : 13 * A.card ≤ scale k ^ 4) : weight k A ≤ (1/2:ℝ)^(4*scale k) := by
  apply suppressed _ _ _ (scale_pos k)
  · have ht : 2 ≤ scale k := by unfold scale; omega
    have hx : (2*scale k)^2 ≤ scale k ^ 5 := by
      rw [mul_pow, show 5 = 3+2 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 2^2 ≤ 2^3).trans (Nat.pow_le_pow_left ht _))
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hx.trans (many k).le)
  · refine le_trans ?_ (many k).le
    rw [show 5 = 4+1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (distinct k A)).trans ha)

variable (D : ∀ k, ViewObserver k)

def band (k t : ℕ) :=
  Finset.univ.filter fun A : Rows k ↦ prime k ≤ occupied k A ∧
    13 * occupied k A * t ≤ prime k ^ 2

noncomputable def cumulative (k t j : ℕ) :=
  ∑ A ∈ band k t with j ≤ occupied k A, Interaction.coeff (Color.profile D k) A

noncomputable def dense (k t : ℕ) :=
  ∑ A ∈ Finset.univ.filter (fun A : Rows k ↦ prime k ≤ occupied k A ∧
      prime k ^ 2 < 13 * occupied k A * t),
    Interaction.coeff (Color.profile D k) A * weight k A

theorem split (k t : ℕ) :
    remainder D k - dense D k t =
      ∑ A ∈ band k t, Interaction.coeff (Color.profile D k) A * weight k A := by
  rw [remainder, dense, band, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases h : prime k ≤ occupied k A
  · have he := h.trans (distinct k A)
    by_cases hu : 13 * occupied k A * t ≤ prime k ^ 2
    · simp [h,he,hu,not_lt.mpr hu]
    simp [h,he,hu,lt_of_not_ge hu]
  have hz := Sides.multiplier_zero 1 (prime k) (by simp) (hit k A) (lt_of_not_ge h)
  simp [h, weight, hz]

theorem truncate (k t : ℕ) (ht : 0 < t) (hr : 2*t ≤ prime k) (B : ℝ) (hb : 0 ≤ B)
    (hc : ∀ j, prime k ≤ j → 13*j*t ≤ prime k ^ 2 → |cumulative D k t j| ≤ B) :
    |remainder D k - dense D k t| ≤ B * (1/2:ℝ)^(4*t) := by
  rw [split]
  have hu (A : Rows k) (ha : A ∈ band k t) :
      0 ≤ weight k A ∧ weight k A ≤ (1/2:ℝ)^(4*t) :=
    ⟨(weight_range k A).1, suppressed k t A ht hr (Finset.mem_filter.mp ha).2.2⟩
  have hw (A : Rows k) (ha : A ∈ band k t) :
      |∑ B ∈ band k t with weight k A ≤ weight k B, Interaction.coeff (Color.profile D k) B| ≤ B := by
    let s := (band k t).filter fun X ↦ weight k A ≤ weight k X
    obtain ⟨C,hc',hmin⟩ := s.exists_min_image (occupied k)
      ⟨A,Finset.mem_filter.mpr ⟨ha,le_rfl⟩⟩
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hc'
    obtain ⟨hl,hh⟩ := (Finset.mem_filter.mp hm).2
    have he : s = (band k t).filter (fun X ↦ occupied k C ≤ occupied k X) := by
      ext X
      constructor
      · intro hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hmin X hx⟩
      intro hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h₁,hle.trans (ordered _ _ _ h₂)⟩
    have hx := hc _ hl hh
    rw [cumulative, ← he] at hx
    exact hx
  simpa only [sub_zero] using Internal.Shuffle.level_bound (band k t)
    (Interaction.coeff (Color.profile D k)) (weight k) 0 _ B hb (by positivity :
      (0:ℝ) ≤ (1/2:ℝ)^(4*t)) hu hw


/-- A superlogarithmic budget, leaving a threshold within a squared
logarithm of the number of lines. -/
def stages (k : ℕ) := (Nat.log 2 (k+1) + 1)^2

theorem stages_fit (k : ℕ) (hk : 3 ≤ k) : 2 * stages k ≤ prime k := by
  have hs : Nat.log 2 (k+1) + 1 ≤ scale k := by
    exact (Nat.lt_two_pow_self (n := Nat.log 2 (k+1))).trans_le
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine le_trans ?_ (many k).le
  rw [mul_pow, ← pow_mul, show 5 = 4+1 by decide, pow_succ (scale k) 4, mul_comm _ (scale k)]
  exact Nat.mul_le_mul_right _ (by unfold scale; omega)

open scoped Topology in
theorem stages_decay :
    negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^stages k)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by positivity)]
  intro b
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hs
  filter_upwards [eventually_ge_atTop (2^b)] with k hk
  have hb : b ≤ Nat.log 2 (k+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  have he : k^b * (k+1) ≤ 2^stages k := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ k) b)).trans ?_
    rw [← pow_succ]
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (k+1)).le _).trans ?_
    rw [← pow_mul, stages, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hb))
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast he

theorem circular_iff_dense
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k)))
    (hs : ∀ᶠ k in atTop, ∀ j, prime k ≤ j → 13*j*stages k ≤ prime k ^ 2 →
      |cumulative D k (stages k) j| ≤ (2:ℝ)^(3*stages k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |dense D k (stages k)|) := by
  refine (circular_iff_many_pairs D hz hc).trans (Internal.Shuffle.transfer _ _ ?_)
  refine negligible_of_eventuallyLE ?_ stages_decay
  filter_upwards [hs, eventually_ge_atTop 3] with k hk hn
  apply ENNReal.ofReal_le_ofReal
  refine (truncate D k (stages k) (by unfold stages; positivity) (stages_fit k hn)
    _ (by positivity : 0 ≤ (2:ℝ)^(3*stages k)) hk).trans ?_
  rw [show 4*stages k = 3*stages k + stages k by omega, pow_add, ← mul_assoc, ← mul_pow,
    show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]

end FormalProof4FHE.LWE.GSWOneCircular.Lines
