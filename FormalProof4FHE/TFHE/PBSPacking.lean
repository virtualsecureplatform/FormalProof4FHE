module

public import FormalProof4FHE.TFHE.PBSStockham
public import FormalProof4FHE.TFHE.PBSFFT

@[expose] public section

/-!
# Interleaved half spectra and the torus transform

The input twist packs real coefficients j and j+512 into one complex
number. The resulting positive-sign transform evaluates at exponents
4k+1. The other roots are their conjugates. In the opposite direction,
the final twist includes the factor 1/512.
-/

open scoped ComplexConjugate

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

abbrev Half := Fin 512
abbrev Packed := Vec 512

def even (k : Half) : Index := ⟨2*k.val, by omega⟩
def mirror (k : Half) : Index := ⟨1023-2*k.val, by omega⟩

def frequencies : Half ⊕ Half ≃ Index where
  toFun := Sum.elim even mirror
  invFun k := if k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩
    else .inr ⟨(1023-k.val)/2, by omega⟩
  left_inv k := by
    dsimp only
    cases k <;> split <;> simp only [Sum.elim_inl, Sum.elim_inr, even, mirror] at *
    · apply congrArg Sum.inl
      exact Fin.ext (by dsimp; omega)
    · omega
    · omega
    · apply congrArg Sum.inr
      exact Fin.ext (by dsimp; omega)
  right_inv k := by
    dsimp only
    split <;> apply Fin.ext <;> simp only [Sum.elim_inl, Sum.elim_inr, even, mirror] <;> omega

theorem freq_sum {α : Type*} [AddCommMonoid α] (f : Index → α) :
    ∑ k, f k = ∑ k, f (even k) + ∑ k, f (mirror k) := by
  rw [← frequencies.sum_comp, Fintype.sum_sum_type]
  rfl

def expand (z : Packed) : Spectrum :=
  fun k => Sum.elim z (fun j => conj (z j)) (frequencies.symm k)

theorem even_eq (z : Packed) (k : Half) : expand z (even k) = z k := by
  change expand z (frequencies (.inl k)) = _
  rw [expand, Equiv.symm_apply_apply]
  rfl

theorem mirror_eq (z : Packed) (k : Half) : expand z (mirror k) = conj (z k) := by
  change expand z (frequencies (.inr k)) = _
  rw [expand, Equiv.symm_apply_apply]
  rfl

theorem expand_sub (x y : Packed) : expand (x-y) = expand x - expand y := by
  funext k
  obtain ⟨i,rfl⟩ := frequencies.surjective k
  cases i <;> simp [expand]

theorem expand_mass (z : Packed) : mass (expand z) = 2 * total z := by
  rw [mass, freq_sum]
  simp only [even_eq, mirror_eq, Complex.norm_conj, two_mul, total]

theorem expand_energy (z : Packed) : power (expand z) = 2 * power z := by
  rw [power, freq_sum]
  simp only [even_eq, mirror_eq, Complex.norm_conj, two_mul, power]

theorem mirror_basis (k : Half) (j : ℤ) : basis (mirror k) j = conj (basis (even k) j) := by
  have he : (mirror k).val + (even k).val = 1023 := by simp only [even,mirror]; omega
  have hv : ((mirror k).val:ℤ) = 1023 - (even k).val := by omega
  rw [basis, basis, conj_turn, hv]
  conv_rhs => rw [← one_mul (turn _), ← turn_full j, ← turn_add]
  congr 1
  ring

theorem high_basis (k i : Half) :
    basis (even k) (Fin.natAdd 512 i).val = basis (even k) i.val * Complex.I := by
  have hi : turn 512 = Complex.I := by
    rw [turn]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  have h : (2*((even k).val:ℤ)+1)*(Fin.natAdd 512 i).val =
      (2*((even k).val:ℤ)+1)*i.val + (2048*(k.val:ℤ)+512) := by
    simp only [even, Fin.val_natAdd]
    push_cast
    ring
  rw [basis, h, turn_add, turn_add, turn_full, one_mul, hi, basis]

def pack (a : Poly) : Packed :=
  fun j => (a (Fin.castAdd 512 j) : ℂ) + (a (Fin.natAdd 512 j):ℂ) * Complex.I

def twist (a : Poly) : Packed := fun j => pack a j * turn j.val

theorem twist_energy (a : Poly) : power (twist a) = ∑ i : Index, (a i : ℝ)^2 := by
  rw [Fin.sum_univ_add (a := 512) (b := 512), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [twist, norm_mul, norm_turn, mul_one, ← Complex.normSq_eq_norm_sq]
  simp [pack, Complex.normSq_apply, pow_two]

theorem even_basis (k i : Half) :
    basis (even k) i.val = turn i.val * turn (4*k.val*i.val) := by
  rw [basis, ← turn_add]
  congr 1
  simp only [even]
  push_cast
  ring

theorem transform_even (a : Poly) (k : Half) :
    transform a (even k) = dft 4 (twist a) k := by
  rw [transform, Fin.sum_univ_add (a := 512) (b := 512), ← Finset.sum_add_distrib, dft]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [high_basis, Fin.val_castAdd, even_basis, twist, pack]
  ring

theorem transform_packed (a : Poly) : expand (dft 4 (twist a)) = transform a := by
  funext k
  obtain ⟨i,rfl⟩ := frequencies.surjective k
  cases i with
  | inl k => exact (even_eq _ k).trans (transform_even a k).symm
  | inr k =>
    change expand _ (mirror k) = transform a (mirror k)
    rw [mirror_eq, ← transform_even]
    simp only [transform, mirror_basis, map_sum, map_mul, map_intCast]

def index (j : Index) : Half := ⟨j.val%512, by omega⟩

def unpack (j : Index) (z : ℂ) : ℝ :=
  if j.val < 512 then z.re else z.im

theorem unpack_sub (j : Index) (z t : ℂ) :
    |unpack j z - unpack j t| ≤ ‖z-t‖ := by
  unfold unpack
  split
  · exact Complex.abs_re_le_norm (z-t)
  · exact Complex.abs_im_le_norm (z-t)

theorem inverse_pair (z : Packed) (j : Index) :
    inverse (expand z) j = (∑ k, z k * conj (basis (even k) j.val)).re / 512 := by
  rw [inverse, freq_sum]
  have he (k : Half) : expand z (mirror k) * conj (basis (mirror k) j.val) =
      conj (z k * conj (basis (even k) j.val)) := by
    simp only [mirror_eq, mirror_basis, map_mul]
  simp_rw [he, even_eq, ← map_sum, Complex.add_re, Complex.conj_re]
  ring

theorem inverse_low (z : Packed) (i : Half) :
    (∑ k, z k * conj (basis (even k) i.val)) =
      dft (-4) z i * turn (-i.val : ℤ) := by
  rw [dft, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [even_basis, map_mul, conj_turn, conj_turn,
    show -(4*(k.val:ℤ)*i.val) = -4*i.val*k.val by ring]
  ring

theorem inverse_packed (z : Packed) (j : Index) :
    inverse (expand z) j =
      unpack j (dft (-4) z (index j) * turn (-(index j).val : ℤ)) / 512 := by
  rw [inverse_pair]
  by_cases hj : j.val < 512
  · have hi : j = Fin.castAdd 512 (index j) := by
      apply Fin.ext
      simp only [Fin.val_castAdd, index]
      omega
    rw [unpack, ite_eq_left hj]
    conv_lhs => rw [hi, Fin.val_castAdd, inverse_low]
  · have hi : j = Fin.natAdd 512 (index j) := by
      apply Fin.ext
      simp only [Fin.val_natAdd, index]
      omega
    rw [unpack, ite_eq_right hj]
    conv_lhs => rw [hi]
    simp_rw [high_basis, map_mul, Complex.conj_I, ← mul_assoc, ← Finset.sum_mul, inverse_low]
    simp

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham
