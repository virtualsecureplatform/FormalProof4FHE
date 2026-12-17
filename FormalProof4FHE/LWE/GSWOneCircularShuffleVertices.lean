import FormalProof4FHE.LWE.GSWOneCircularShuffleHost

/-! # Grouping all row subsets by their exact set of secret coordinates -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction

variable {d : ℕ} (m r c : ℕ) (F : Groups (d.choose 2) → ℝ)

noncomputable def inducedValue (U : Groups d) :=
  localSum m r c F (induced U)

theorem exact_support (U : Groups d) :
    coeff (inducedValue m r c F) U =
      ∑ A, if vertices A = U then filtered r (r^2) m (rounds c) (coeff F) A else 0 := by
  rw [← one_mul (coeff _ U)]
  apply unique _ (fun V ↦ ∑ A, if vertices A = V then
    filtered r (r^2) m (rounds c) (coeff F) A else 0)
  intro V
  rw [one_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold inducedValue localSum Color.sumOn
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [monomialAt, inside_iff]

noncomputable def beyond :=
  ∑ A ∈ Finset.univ.filter (fun A : Groups (d.choose 2) ↦ c*r < (vertices A).card),
    coeff F A * weight (r^2) m r A ^ rounds c

theorem difference_support :
    moment (r^2) m r (rounds c) (coeff F) - beyond m r c F =
      ∑ U ∈ small d (c*r), coeff (inducedValue m r c F) U := by
  simp_rw [exact_support]
  rw [Finset.sum_comm, moment, beyond, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases h : c*r < (vertices A).card
  · simp [small, h, not_le.mpr h]
  simp [small, h, le_of_not_gt h, filtered]

theorem exact_bound (hf : ∀ A, |F A| ≤ 1) (hm : 0 < m) (hr : 8 ≤ r)
    (hc : (3*c^2)^2 ≤ r) (hd : r^2*m + 4*r ≤ d) (U : Groups d) (hs : U.card ≤ c*r) :
    |coeff (inducedValue m r c F) U| ≤
      (2:ℝ)^(c*r) * (1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r) := by
  let B := 1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r
  rw [inversion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := U.powerset) (g := fun _ ↦ B) (fun W _ ↦ ?_)).trans ?_
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    apply host_bound m r c (c^2) F hf hm hr hc hd
    rw [← mul_pow]
    exact (induced_card _).trans (Nat.pow_le_pow_left
      ((Finset.card_le_card Finset.sdiff_subset).trans hs) 2)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
    (by unfold B; positivity)

theorem truncate_vertices (hf : ∀ A, |F A| ≤ 1) (hm : 0 < m) (hr : 8 ≤ r)
    (hc : (3*c^2)^2 ≤ r) (hd : r^2*m + 4*r ≤ d) (hn : d ≤ 2*r^5) :
    |moment (r^2) m r (rounds c) (coeff F) - beyond m r c F| ≤ (1/2:ℝ)^r := by
  have hp : 0 < r := by omega
  have hu : (d+1)*2 ≤ r^12 := by
    have h₁ : 6*r^5 ≤ r^12 := by
      rw [show 12 = 7+5 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (le_trans (by decide : 6 ≤ 8^7) (Nat.pow_le_pow_left hr _))
    have h₂ : 1 ≤ r^5 := Nat.one_le_pow _ _ hp
    omega
  rw [difference_support]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun U h ↦
    exact_bound m r c F hf hm hr hc hd U (Finset.mem_filter.mp h).2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have ht : ((small d (c*r)).card : ℝ) * 2^(c*r) ≤ ((r:ℝ)^12)^(c*r) := by
    exact_mod_cast (Nat.mul_le_mul_right (2^(c*r)) (small_card d (c*r))).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hu _)
  refine (mul_le_mul_of_nonneg_right ht (by positivity :
    (0:ℝ) ≤ 1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r)).trans ?_
  rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped FormalProof4FHE ENNReal

variable (D : ∀ k, ViewObserver k)

noncomputable def manyVertices (c k : ℕ) :=
  beyond (sourceDimension k) (scale k) c (Color.profile D k)

theorem vertex_error (c : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal |response D (rounds c) k - manyVertices D c k|) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [Filter.eventually_ge_atTop (8+(3*c^2)^2)] with k hk
  apply ENNReal.ofReal_le_ofReal
  have hr : 8 ≤ scale k := by unfold scale; omega
  have hc : (3*c^2)^2 ≤ scale k := by unfold scale; omega
  have hm : 0 < sourceDimension k := pow_pos (scale_pos k) _
  refine (truncate_vertices (sourceDimension k) (scale k) c (Color.profile D k)
    (value_bound _ _ _) hm hr hc (space k (by omega)) ?_).trans ?_
  · rw [← Interaction.size k, sourceDimension]
    exact le_of_eq (by ring)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)

theorem circular_iff_many_vertices (c : ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j < rounds c, negligible (fun k ↦ ENNReal.ofReal (cost D j k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |manyVertices D c k|) :=
  (circular_iff_power D _ hz hc).trans (transfer _ _ (vertex_error D c))

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
