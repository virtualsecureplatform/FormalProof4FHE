import FormalProof4FHE.LWE.GSWOneCircularInternalFamily
import FormalProof4FHE.LWE.GSWOneCircularInternalMatching

/-! # Signed class totals for interactions containing a large matching -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d b m : ℕ} (e : (Fin 2 × Fin b) × Fin m ≃ Fin d) (r : ℕ)

local notation "Rows" => Groups (d.choose 2)

def counts (A : Rows) :=
  ((touches (side e 0) A).card, (touches (side e 1) A).card)

def classes (b r : ℕ) := Finset.Icc r b ×ˢ Finset.Icc r b

def fiber (ij : ℕ × ℕ) :=
  Finset.univ.filter fun A : Rows ↦ counts e A = ij

theorem fiber_matching (ij : ℕ × ℕ) (hij : ij ∈ classes b r) (A : Rows)
    (ha : A ∈ fiber e ij) : hasMatching r A := by
  rw [← (Finset.mem_filter.mp ha).2] at hij
  exact forces_matching e r A ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp hij).1).1,
    (Finset.mem_Icc.mp (Finset.mem_product.mp hij).2).1⟩

variable (f : Groups (d.choose 2) → ℝ)

noncomputable def total (ij : ℕ × ℕ) := ∑ A ∈ fiber e ij, f A

noncomputable def mass := ∑ ij ∈ classes b r, |total e f ij|

theorem grouped (hn : 1*r^2 ≤ b) :
    project e r f = ∑ ij ∈ classes b r,
      total e f ij * Sides.kernel 1 r b ij.2 * Sides.kernel 1 r b ij.1 := by
  let U := Finset.univ.filter (fun A : Rows ↦
    r ≤ (touches (side e 0) A).card ∧ r ≤ (touches (side e 1) A).card)
  have hm (A : Rows) (ha : A ∈ U) : counts e A ∈ classes b r := by
    obtain ⟨h₀,h₁⟩ := (Finset.mem_filter.mp ha).2
    have hu (i : Fin 2) : (touches (side e i) A).card ≤ b := by
      simpa using Finset.card_le_univ (touches (side e i) A)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h₀,hu 0⟩,
      Finset.mem_Icc.mpr ⟨h₁,hu 1⟩⟩
  unfold project
  rw [← Finset.sum_fiberwise_of_maps_to (g := counts e) hm]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have he : U.filter (fun A ↦ counts e A = ij) = fiber e ij := by
    ext A
    simp only [U, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨And.right, fun h ↦ ⟨?_,h⟩⟩
    rw [← h] at hij
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp hij).1).1,
      (Finset.mem_Icc.mp (Finset.mem_product.mp hij).2).1⟩
  rw [he, total, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  rw [← (Finset.mem_filter.mp ha).2, counts, Sides.kernel_eq 1 r hn, Sides.kernel_eq 1 r hn]

theorem project_bound (hn : 1*r^2 ≤ b) (hr : 0 < r) :
    |project e r f| ≤ ((2*r+1 : ℕ) : ℝ)^2 * mass e r f := by
  rw [grouped e r f hn, mass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
  rw [abs_mul, abs_mul, sq, mul_comm _ |total e f ij|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Sides.kernel_bound 1 r hr _) (abs_nonneg _)) (abs_nonneg _) |>.trans
    (mul_le_mul_of_nonneg_left (Sides.kernel_bound 1 r hr _) (by positivity))

set_option maxHeartbeats 600000 in
theorem circular_of_mass (D : ∀ k, ViewObserver k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (mass (partition k) (scale k)
      (coeff (Color.profile D k))))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_survivors D hz hc).mpr
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1) + 1)^2
  refine negligible_of_le ?_ (negligible_polynomial_mul ht P)
  intro k
  have hp : P.eval k = (2 * scale k + 1)^2 := by simp [P, scale]
  rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (project_bound (partition k) (scale k)
    (coeff (Color.profile D k)) (by simp) (scale_pos k))

end FormalProof4FHE.LWE.GSWOneCircular.Internal
