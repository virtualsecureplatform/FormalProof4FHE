module

public import FormalProof4FHE.TFHE.PBSBackend

@[expose] public section

/-!
# Exact reference for the twisted FFT

Use the full set of 1024 odd powers of a primitive 2048th root.
For real input the packed half-spectrum can be completed by conjugation.
This file proves the normalization, energy identity and negacyclic product
formula used to state a sufficient numerical error contract.
-/

open scoped ComplexConjugate

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

noncomputable section

abbrev Poly := Index → ℤ
abbrev Spectrum := Index → ℂ

def turn (n : ℤ) := Complex.exp ((n:ℂ) * (Real.pi * Complex.I / 1024))

theorem turn_add (m n : ℤ) : turn (m+n) = turn m * turn n := by
  simp only [turn, Int.cast_add, add_mul, Complex.exp_add]

theorem turn_mul (m : ℤ) (k : ℕ) : turn (k*m) = turn m ^ k := by
  simp only [turn, Int.cast_mul, Int.cast_natCast, mul_assoc, Complex.exp_nat_mul]

theorem turn_half : turn 1024 = -1 := by
  rw [turn, ← Complex.exp_pi_mul_I]
  congr 1
  norm_num
  ring

theorem turn_full (k : ℤ) : turn (2048*k) = 1 := by
  rw [turn, Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem turn_one {n : ℤ} (h : turn n = 1) : 2048 ∣ n := by
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z, Int.cast_injective (α := ℂ) ?_⟩
  apply mul_right_cancel₀ (show (Real.pi:ℂ) * Complex.I / 1024 ≠ 0 by
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      Complex.I_ne_zero) (by norm_num))
  rw [hz]
  push_cast
  ring

theorem norm_turn (n : ℤ) : ‖turn n‖ = 1 := by
  have he : (n:ℂ) * (Real.pi * Complex.I / 1024) =
      (((n:ℝ) * Real.pi / 1024 : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [turn, he, Complex.norm_exp_ofReal_mul_I]

theorem conj_turn (n : ℤ) : conj (turn n) = turn (-n) := by
  apply mul_left_cancel₀ (show turn n ≠ 0 from Complex.exp_ne_zero _)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_turn, ← turn_add, add_neg_cancel]
  norm_num [turn]

def basis (k : Index) (i : ℤ) : ℂ := turn ((2*k.val+1)*i)

theorem norm_basis (k : Index) (i : ℤ) : ‖basis k i‖ = 1 := norm_turn _

theorem basis_shift (k : Index) (i : ℤ) : basis k (i+1024) = -basis k i := by
  have he : (2*(k.val:ℤ)+1)*(i+1024) = (2*k.val+1)*i + (2048*(k.val:ℤ) + 1024) := by ring
  rw [basis, he, turn_add, turn_add, turn_full, turn_half, one_mul, mul_neg_one, basis]

theorem basis_sub (k : Index) (i j : ℤ) :
    basis k i * conj (basis k j) = basis k (i-j) := by
  rw [basis, basis, conj_turn, ← turn_add, basis, mul_sub, sub_eq_add_neg]

theorem orthogonal (i j : Index) :
    (∑ k : Index, basis k i.val * conj (basis k j.val)) =
      if i = j then 1024 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [basis_sub, sub_self]
    simp [basis, turn, Index]
  rw [ite_eq_right h]
  let d := (i.val:ℤ)-j.val
  have hm : turn (2*d) ≠ 1 := by
    intro e
    obtain ⟨z,he⟩ := turn_one e
    unfold d at he
    apply h
    apply Fin.ext
    omega
  have hp : turn (2*d)^1024 = 1 := by
    rw [← turn_mul, show ((1024:ℕ):ℤ)*(2*d) = 2048*d by norm_num; ring, turn_full]
  have hs : ∑ k : Index, turn (2*d)^k.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => turn (2*d)^k)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hm)
    rw [geom_sum_mul, hp, sub_self, zero_mul]
  have he (k : Index) : basis k i.val * conj (basis k j.val) = turn (2*d)^k.val * turn d := by
    rw [basis_sub, basis, ← turn_mul, ← turn_add]
    apply congrArg turn
    unfold d
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, hs, zero_mul]

def transform (x : Poly) : Spectrum := fun k => ∑ i : Index, (x i:ℂ) * basis k i.val

theorem recover (x : Poly) (j : Index) :
    (∑ k : Index, transform x k * conj (basis k j.val)) = (x j:ℂ) * 1024 := by
  simp only [transform, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal]
  simp

theorem parseval (x : Poly) :
    (∑ k, ‖transform x k‖^2) = 1024 * ∑ i, (x i:ℝ)^2 := by
  apply Complex.ofReal_injective
  have he (k : Index) : ((‖transform x k‖^2 : ℝ):ℂ) =
      ∑ i : Index, transform x k * conj (basis k i.val) * (x i:ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_lhs => rhs; rw [transform, map_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_intCast]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, recover]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- Signed coefficient of an integer polynomial at any integer index. -/
def value (x : Poly) (j : ℤ) := sign j * x (position j)

def convolution (x y : Poly) (j : Index) := ∑ i : Index, x i * value y (j.val-(i.val:ℤ))

private theorem difference_basis (k j i : Index) :
    basis k i.val * conj (basis k j.val) =
      (sign (j.val-(i.val:ℤ)) : ℂ) * conj (basis k (position (j.val-(i.val:ℤ))).val) := by
  have he : basis k i.val * conj (basis k j.val) = conj (basis k (j.val-(i.val:ℤ))) := by
    rw [basis_sub, basis, basis, conj_turn]
    apply congrArg turn
    ring
  rw [he]
  let d := (j.val:ℤ)-i.val
  by_cases h : 0 ≤ d
  · have hp : ((position d).val:ℤ) = d := by simp only [position]; unfold d at *; omega
    have hs : sign d = 1 := by unfold sign; unfold d at *; split <;> omega
    rw [hs, hp, Int.cast_one, one_mul]
  · have hp : ((position d).val:ℤ) = d + 1024 := by simp only [position]; unfold d at *; omega
    have hs : sign d = -1 := by unfold sign; unfold d at *; split <;> omega
    rw [hs, hp, basis_shift, map_neg, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]

theorem product_coefficient (x y : Poly) (j : Index) :
    (∑ k : Index, transform x k * transform y k * conj (basis k j.val)) =
      (convolution x y j : ℂ) * 1024 := by
  have ht (k : Index) :
      transform x k * transform y k * conj (basis k j.val) =
      ∑ i : Index, (transform y k * conj (basis k (position (j.val-(i.val:ℤ))).val)) *
        ((x i:ℂ) * sign (j.val-(i.val:ℤ))) := by
    rw [transform, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (x i:ℂ) * transform y k * difference_basis k j i
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, recover]
  rw [convolution, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold value
  push_cast
  ring

variable {ι : Type*} [Fintype ι]

def dotFD (x y : ι → Spectrum) : Spectrum := fun k => ∑ i, x i k * y i k
def inverse (z : Spectrum) (j : Index) : ℝ :=
  (∑ k : Index, z k * conj (basis k j.val)).re / 1024

theorem inverse_exact (x y : ι → Poly) (j : Index) :
    inverse (dotFD (transform ∘ x) (transform ∘ y)) j =
      ((∑ i, convolution (x i) (y i) j:ℤ):ℝ) := by
  simp only [inverse, dotFD, Function.comp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [product_coefficient, ← Finset.sum_mul, ← Int.cast_sum]
  simp

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier
