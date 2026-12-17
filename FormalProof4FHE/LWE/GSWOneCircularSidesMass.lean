import FormalProof4FHE.LWE.GSWOneCircularSidesFamily

/-! # The signed remainder and a sufficient bound by endpoint class totals -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sides
open Interaction Extrapolate Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Compose (ends counts grid balance classOf)

variable {d : ℕ} (m r : ℕ)

noncomputable def kernel (d h : ℕ) :=
  difference m r fun j ↦ ((d-j).choose h : ℝ) / d.choose h

theorem kernel_eq (hn : m*r^2 ≤ d) (U : Groups d) :
    multiplier m r U = kernel m r d U.card := by
  refine line_congr r (g := fun i ↦ ((d-node m r i).choose U.card : ℝ) / d.choose U.card)
    (fun i hi ↦ ?_)
  have hj : node m r i ≤ d := by
    by_cases h : i = r
    · simp [h, node_center]
    exact (node_range hi h).2.trans hn
  rw [avoid_mean U _ hj, monomial_mean U _ (Nat.sub_le _ _)]

theorem kernel_bound (hr : 0 < r) (h : ℕ) :
    |kernel m r d h| ≤ ((2*r+1 : ℕ) : ℝ) := by
  unfold kernel
  refine (approximation m r _ 0 (by simpa using hr) 1 ?_).trans (by simp)
  intro i _
  simp only [Polynomial.eval_zero, sub_zero, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ ((d-node m r i).choose h : ℝ) / d.choose h)]
  by_cases hh : h ≤ d
  · apply (div_le_one (by exact_mod_cast Nat.choose_pos hh : (0:ℝ) < d.choose h)).mpr
    exact_mod_cast Nat.choose_le_choose h (Nat.sub_le _ _)
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hh)]

local notation "Rows" => Groups (d.choose 2)

noncomputable def tailMass (F : Rows → ℝ) :=
  ∑ ij ∈ grid d, if r ≤ ij.1 ∧ r ≤ ij.2 then |balance F ij| else 0

variable {q : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "F" => Color.value a χ K

theorem grouped (hn : m*r^2 ≤ d) :
    residual m r (gap a χ K) =
      ∑ ij ∈ grid d, if r ≤ ij.1 ∧ r ≤ ij.2 then
        balance F ij * kernel m r d ij.2 * kernel m r d ij.1 else 0 := by
  have hm (A : Rows) (_ : A ∈ (Finset.univ : Finset Rows)) : counts A ∈ grid d := by
    have h (b : Bool) : (ends b A).card < d + 1 := by
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (ends b A))
    simp [counts, grid, h]
  rw [survivors m r a χ K hn, Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := counts) hm]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hs (f : Rows → ℝ) :
      (if r ≤ ij.1 ∧ r ≤ ij.2 then ∑ A ∈ classOf d ij, f A else 0) =
      ∑ A ∈ classOf d ij, if r ≤ ij.1 ∧ r ≤ ij.2 then f A else 0 := by
    by_cases h : r ≤ ij.1 ∧ r ≤ ij.2 <;> simp [h]
  rw [balance, Finset.sum_mul, Finset.sum_mul, hs]
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  rw [← (Finset.mem_filter.mp ha).2, counts, kernel_eq m r hn, kernel_eq m r hn]

theorem bound (hn : m*r^2 ≤ d) (hr : 0 < r) :
    |residual m r (gap a χ K)| ≤ ((2*r+1 : ℕ) : ℝ)^2 * tailMass r F := by
  rw [grouped m r a χ K hn, tailMass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
  split
  · rw [abs_mul, abs_mul, sq, mul_comm _ |balance F ij|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kernel_bound m r hr _) (abs_nonneg _)) (abs_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_left (kernel_bound m r hr _) (by positivity))
  simp

theorem circular_of_tail (D : ∀ k, ViewObserver k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (tailMass (scale k) (Color.profile D k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_survivors D hz hc).mpr
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1) + 1)^2
  refine negligible_of_le ?_ (negligible_polynomial_mul ht P)
  intro k
  have hp : P.eval k = (2 * scale k + 1)^2 := by simp [P, scale]
  rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (bound (sourceDimension k) (scale k) (cutoff k) (narrow k)
    (High.observer Slot.full D k) (fits k) (Nat.succ_pos _))

end FormalProof4FHE.LWE.GSWOneCircular.Sides
