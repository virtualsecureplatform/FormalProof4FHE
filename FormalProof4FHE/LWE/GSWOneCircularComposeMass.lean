import FormalProof4FHE.LWE.GSWOneCircularComposeFamily

/-! # Signed sums grouped by the two endpoint counts -/

open Filter
open scoped FormalProof4FHE ENNReal Topology BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Compose
open Interaction Color Oriented Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ}
local notation "Rows" => Groups (d.choose 2)

def ends (b : Bool) (A : Rows) := A.image (owner fun _ ↦ b)

def counts (A : Rows) := ((ends true A).card, (ends false A).card)

def classOf (d : ℕ) (ij : ℕ × ℕ) :=
  Finset.univ.filter fun A : Groups (d.choose 2) ↦ counts A = ij

def grid (d : ℕ) := Finset.range (d+1) ×ˢ Finset.range (d+1)

variable (F : Groups (d.choose 2) → ℝ)

noncomputable def balance (ij : ℕ × ℕ) := ∑ A ∈ classOf d ij, coeff F A

/-- The weight uses only the smaller of the two counts. -/
noncomputable def massSum :=
  ∑ ij ∈ grid d, (2:ℝ)^(min ij.1 ij.2) * |balance F ij|

noncomputable def weight (r : ℕ) (A : Rows) :=
  occupancy r (ends true A) * occupancy r (ends false A)

theorem weight_eq (r : ℕ) (A B : Rows) (h : counts A = counts B) :
    weight r A = weight r B := by
  unfold counts at h
  rw [Prod.mk.injEq] at h
  rw [weight, weight, same_order r _ _ h.1, same_order r _ _ h.2]

theorem weight_bound (r : ℕ) [NeZero r] (A : Rows) :
    2^r * |weight r A| ≤ (2:ℝ)^min (counts A).1 (counts A).2 := by
  have hu (X : Groups d) : |occupancy r X| ≤ 1 := by
    unfold occupancy
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun φ _ ↦ ?_)
    split <;> norm_num
  have hz (X : Groups d) (hx : X.card ≤ r) : occupancy r X = 0 := by
    unfold occupancy
    exact Finset.expect_eq_zero fun φ _ ↦ ite_eq_right (not_lt.mpr
      (Finset.card_image_le.trans hx))
  by_cases h : r ≤ min (counts A).1 (counts A).2
  · refine (mul_le_of_le_one_right (by positivity) ?_).trans
      (pow_le_pow_right₀ (by norm_num) h)
    rw [weight, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu _)).trans (hu _)
  · rw [weight]
    rcases min_lt_iff.mp (lt_of_not_ge h) with h | h
    · rw [hz (ends true A) h.le, zero_mul, abs_zero, mul_zero]
      positivity
    · rw [hz (ends false A) h.le, mul_zero, abs_zero, mul_zero]
      positivity

theorem joint_bound (r : ℕ) [NeZero r] :
    2^r * |sumOn (sweep (coeff F) r ((both d).map owner)) Finset.univ| ≤ massSum F := by
  have hm (A : Rows) (_ : A ∈ (Finset.univ : Finset Rows)) : counts A ∈ grid d := by
    have h (b : Bool) : (ends b A).card < d + 1 := by
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (ends b A))
    simp [counts, grid, h]
  have hs : sumOn (sweep (coeff F) r ((both d).map owner)) Finset.univ =
      ∑ A : Rows, weight r A * coeff F A := by
    simp [sumOn, sweep, both, monomialAt, weight, ends]
  rw [hs, ← Finset.sum_fiberwise_of_maps_to (g := counts) hm]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity :
    (0:ℝ) ≤ 2^r)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  change 2^r * |∑ A ∈ classOf d ij, weight r A * coeff F A| ≤ _
  rcases (classOf d ij).eq_empty_or_nonempty with he | ⟨B,hb⟩
  · simp [balance, he]
  have hij := (Finset.mem_filter.mp hb).2
  have hf : (∑ A ∈ classOf d ij, weight r A * coeff F A) = weight r B * balance F ij := by
    rw [balance, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A ha ↦ by
      rw [weight_eq r A B ((Finset.mem_filter.mp ha).2.trans hij.symm)]
  rw [hf, abs_mul, ← mul_assoc, ← hij]
  exact mul_le_mul_of_nonneg_right (weight_bound r B) (abs_nonneg _)

theorem circular_of_balances (D : ∀ k, ViewObserver k) (B : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ P, negligible (fun k ↦ ENNReal.ofReal (binaryGap D (colors P) pairPlans k)))
    (hm : ∀ᶠ k in atTop, massSum (profile D k) ≤ B.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine circular_of_remainders D B (fun P ↦ remaining D (colors P) pairPlans)
    hz (fun P ↦ error D (colors P) pairPlans _ (loss P) (hc P)) ?_
  intro P
  filter_upwards [hm] with k hk
  exact (joint_bound (profile D k) (colors P k)).trans hk

end FormalProof4FHE.LWE.GSWOneCircular.Compose
