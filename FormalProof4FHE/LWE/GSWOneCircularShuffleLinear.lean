import FormalProof4FHE.LWE.GSWOneCircularShufflePower
import FormalProof4FHE.LWE.GSWOneCircularShuffleSize

/-! # An unconditional cutoff at any fixed multiple of the scale -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction

variable {d : ℕ} (m r c : ℕ)
local notation "Rows" => Groups (d.choose 2)

theorem linear_cap (A : Rows) (hr : 8 ≤ r) (hc : c^2 ≤ r) (hs : A.card ≤ c*r) :
    cap (r^2) r A * (r:ℝ)^r ≤ 1 := by
  classical
  have hm : (matchings r A).card ≤ A.card.choose (2*r) := by
    rw [← Finset.card_powersetCard]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have he : (matchings r A).card * r^r ≤ (r^2)^(2*r) := by
    refine (Nat.mul_le_mul_right _ (hm.trans (Nat.choose_le_pow _ _))).trans ?_
    rw [pow_mul, ← mul_pow, pow_mul]
    apply Nat.pow_le_pow_left
    refine (Nat.mul_le_mul_right r (Nat.pow_le_pow_left hs 2)).trans ?_
    rw [mul_pow]
    exact (Nat.mul_le_mul_right r (Nat.mul_le_mul_right _ hc)).trans (by apply le_of_eq; ring)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity :
    (0:ℝ) ≤ (r:ℝ)^r)).trans ?_
  have hp : 0 < r := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast he

theorem cap_pair (A : Rows) (hr : 8 ≤ r) (hu : cap (r^2) r A * (r:ℝ)^r ≤ 1) :
    (((2*r+1 : ℕ) : ℝ)^2 * cap (r^2) r A)^2 * (r:ℝ)^r ≤ 1 := by
  have hp : 0 < r := by omega
  have hf : (((2*r+1 : ℕ) : ℝ)^2)^2 ≤ (r:ℝ)^r := by
    have he : 2*r+1 ≤ r^2 := by nlinarith
    have hu : ((2*r+1)^2)^2 ≤ r^r := by
      refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left he 2) 2).trans ?_
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hp hr
    exact_mod_cast hu
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
    (by positivity : (0:ℝ) ≤ (r:ℝ)^r)).trans ?_
  have hn : 0 ≤ cap (r^2) r A := by unfold cap; positivity
  calc
    _ = (cap (r^2) r A * (r:ℝ)^r)^2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hu

theorem pair_bound (A : Rows) (hm : 0 < m) (hr : 8 ≤ r) (hc : c^2 ≤ r)
    (hd : r^2*m + 4*r ≤ d) (hs : A.card ≤ c*r) :
    |weight (r^2) m r A|^2 * (r:ℝ)^r ≤ 1 := by
  have hp : 0 < r := by omega
  have hw := weight_bound (r^2) m r A (by positivity) hm hp (by simp) hd
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw 2)
    (by positivity : (0:ℝ) ≤ (r:ℝ)^r)).trans (cap_pair r A hr (linear_cap r c A hr hc hs))

def rounds (c : ℕ) := 2*(12*c+1)

theorem power_decay (x : ℝ) (hx : 0 ≤ x) (hr : 8 ≤ r) (hz : x^2 * (r:ℝ)^r ≤ 1) :
    x^rounds c ≤ 1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r := by
  have hp : 0 < r := by omega
  have he := pow_le_one₀ (by positivity) hz (n := 12*c+1)
  rw [mul_pow, ← pow_mul, ← pow_mul, show r*(12*c+1) = 12*(c*r)+r by ring,
    pow_add, pow_mul (r:ℝ) 12, ← mul_assoc] at he
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_div, inv_pow,
    ← one_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by exact_mod_cast (show 2 ≤ r by omega) : (2:ℝ) ≤ r) r) (by positivity)).trans he

theorem attenuation (A : Rows) (hm : 0 < m) (hr : 8 ≤ r) (hc : c^2 ≤ r)
    (hd : r^2*m + 4*r ≤ d) (hs : A.card ≤ c*r) :
    |weight (r^2) m r A|^rounds c ≤ 1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r := by
  exact power_decay r c _ (abs_nonneg _) hr (pair_bound m r c A hm hr hc hd hs)

noncomputable def rest (F : Groups (d.choose 2) → ℝ) :=
  ∑ A ∈ Finset.univ.filter (fun A : Rows ↦ c*r < A.card),
    coeff F A * weight (r^2) m r A ^ rounds c

theorem truncate_linear (F : Groups (d.choose 2) → ℝ) (hf : ∀ A, |F A| ≤ 1)
    (hm : 0 < m) (hr : 8 ≤ r) (hc : c^2 ≤ r)
    (hd : r^2*m + 4*r ≤ d) (hn : d ≤ 2*r^5) :
    |moment (r^2) m r (rounds c) (coeff F) - rest m r c F| ≤ (1/2:ℝ)^r := by
  have hp : 0 < r := by omega
  have hu : (d.choose 2+1)*2 ≤ r^12 := by
    have h₁ := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hn 2)
    have h₂ : 10*r^10 ≤ r^12 := by
      rw [show 12 = 2+10 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have h₃ : 1 ≤ r^10 := Nat.one_le_pow _ _ hp
    nlinarith
  have hs : (∑ A ∈ small (d.choose 2) (c*r), |coeff F A|) ≤ ((r:ℝ)^12)^(c*r) := by
    refine (small_mass F hf (c*r)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _
  rw [moment, ← Finset.sum_filter_add_sum_filter_not _ (fun A : Rows ↦ A.card ≤ c*r)]
  simp only [not_le, rest, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let B := 1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r
  refine (Finset.sum_le_sum (s := small (d.choose 2) (c*r)) (g := fun A ↦ |coeff F A| * B)
    (fun A ha ↦ ?_)).trans ?_
  · rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (attenuation m r c A hm hr hc hd
      (Finset.mem_filter.mp ha).2) (abs_nonneg _)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hs (by unfold B; positivity : 0 ≤ B)).trans ?_
  unfold B
  rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
