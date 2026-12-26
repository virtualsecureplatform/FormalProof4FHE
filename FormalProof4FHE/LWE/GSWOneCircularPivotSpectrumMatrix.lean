import FormalProof4FHE.LWE.GSWOneCircularWalshBandSecurity
import FormalProof4FHE.LWE.GSWOneCircularOrientationResidualTail
import FormalProof4FHE.LWE.GSWOneCircularOrientationRankBound

/-! # The diagonal of a double Walsh transform -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open NativeSpan (mass applyRow matrix_kernel weighted)
open WalshProduct (energy factor signal)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (prepare sample)
open OrientationResidual (residual)
open OrientationBudget (rounds ratio)

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Mat" => Matrix (Bits n) (Bits n) ℝ

theorem trace_bound (A : Mat) :
    (∑ i, |A i i|)^2 ≤ (A.rank : ℝ) * ∑ i, ∑ j, (A i j)^2 := by
  obtain ⟨P,hp,he⟩ := matrix_kernel A
  have ht : (∑ i, |A i i|) ≤
      ∑ i, applyRow (fun i j ↦ |P i j|) i (fun j ↦ |A i j|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [he i i]
    simpa only [applyRow,abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j ↦ P i j * A i j) Finset.univ
  have hm := weighted (fun i j ↦ |P i j|) (fun i j ↦ |A i j|)
  rw [AdviceRank.absolute,AdviceRank.absolute (fun i j ↦ A i j),hp] at hm
  exact (pow_le_pow_left₀ (by positivity) ht _).trans hm

noncomputable def transform (A : Mat) : Mat :=
  Matrix.of (fun i w ↦ coefficient (A i) w)

theorem rank (A : Mat) : (transform A).rank ≤ A.rank := by
  let H : Mat := Matrix.of fun t w ↦ (walsh w t : ℝ) / Fintype.card (Bits n)
  have h : transform A = A * H := by
    ext i w
    simp only [transform,Matrix.of_apply,Matrix.mul_apply,coefficient,
      Fintype.expect_eq_sum_div_card,H,Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_div_assoc,mul_comm (A i t)]
  rw [h]
  exact Matrix.rank_mul_le_left A H

theorem parseval (f : Fn) : (∑ w, (coefficient f w)^2) = 𝔼 s, (f s)^2 := by
  simp only [coefficient,Fintype.expect_eq_sum_div_card]
  exact SearchFiber.parseval _

noncomputable def both (A : Mat) : Mat := transform (transform A)ᵀ

theorem both_rank (A : Mat) : (both A).rank ≤ A.rank := by
  rw [both]
  apply (rank _).trans
  rw [Matrix.rank_transpose]
  exact rank _

theorem both_energy (A : Mat) (ha : ∀ i j, |A i j| ≤ 1) :
    (∑ i, ∑ j, (both A i j)^2) ≤ 1 := by
  simp only [both,transform,Matrix.of_apply,parseval,Matrix.transpose_apply]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun i _ ↦ by
    simpa only [sq_abs] using energy (A i) (ha i)

noncomputable def mean (A : Mat) : Fn := fun s ↦ 𝔼 b, A b (combine b s)

theorem diagonal (A : Mat) (w : K) : coefficient (mean A) w = both A w w := by
  simp only [coefficient,mean,Finset.mul_expect]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun b _ ↦ NativeBias.shift_coefficient (A b) b w

theorem spectral (A : Mat) (ha : ∀ i j, |A i j| ≤ 1) :
    (∑ w, |coefficient (mean A) w|)^2 ≤ (A.rank : ℝ) := by
  simp only [diagonal]
  refine (trace_bound _).trans ?_
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (both_energy A ha)).trans
    (by exact_mod_cast both_rank A)

end

end FormalProof4FHE.LWE.GSWOneCircular.PivotSpectrum
