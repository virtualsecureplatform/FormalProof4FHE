import FormalProof4FHE.LWE.GSWOneCircularSecurity

/-! # A public affine representation of hidden integer wrap counts

Write q = W M. Dividing each public representative by M represents W
times the integer wrap count of the corresponding noisy equation. The
compiler only uses the public transcript. The integer quotient involving
the secret is used in the analysis alone. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Carry
open Product TFHE.NoiseBounds

variable {q n r M W : ℕ} [NeZero q]

def bit (s : Fin n → Bool) (i : Fin n) : ℤ := if s i then 1 else 0

omit [NeZero q] in
@[simp] theorem bit_cast (s : Fin n → Bool) (i : Fin n) :
    (bit s i : ZMod q) = GSWSelfKey.binaryEmbed s i := by
  cases hi : s i <;> simp [bit, hi, GSWSelfKey.binaryEmbed]

def lift (x : ZMod q) : ℤ := x.val

@[simp] theorem cast_lift (x : ZMod q) : (lift x : ZMod q) = x := by
  simp [lift]

variable (s : Fin n → Bool) (X : BatchTranscript (ZMod q) n r) (j : Fin r)

def error : ℤ := LatticeCrypto.centeredRepr (X.2 j - vecMul (GSWSelfKey.binaryEmbed s) X.1 j)

def numerator : ℤ := (∑ i, bit s i * lift (X.1 i j)) - lift (X.2 j) + error s X j

def wraps : ℤ := numerator s X j / q

theorem exact_wraps : (q : ℤ) * wraps s X j = numerator s X j := by
  apply Int.mul_ediv_cancel_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [numerator, error, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul,
    bit_cast, cast_lift, ← LatticeCrypto.centeredRepr_intCast]
  simp [vecMul, dotProduct]

def rounded (M : ℕ) : Term q n :=
  (fun i ↦ ((lift (X.1 i j) / (M : ℤ) : ℤ) : ZMod q),
    -((lift (X.2 j) / (M : ℤ) : ℤ) : ZMod q))

def residual (M W : ℕ) : ℤ :=
  (∑ i, bit s i * (lift (X.1 i j) / (M : ℤ))) - lift (X.2 j) / (M : ℤ) -
    W * wraps s X j

theorem residual_eq (hm : q = M * W) :
    (M : ℤ) * residual s X j M W =
      lift (X.2 j) % (M : ℤ) - (∑ i, bit s i * (lift (X.1 i j) % (M : ℤ))) -
        error s X j := by
  have he := exact_wraps s X j
  rw [show (q : ℤ) = (M : ℤ) * W by exact_mod_cast hm, numerator] at he
  have hs : (M : ℤ) * (∑ i, bit s i * (lift (X.1 i j) / (M : ℤ))) =
      (∑ i, bit s i * lift (X.1 i j)) - ∑ i, bit s i * (lift (X.1 i j) % (M : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Int.mul_ediv_self, mul_sub]
  unfold residual
  rw [mul_sub, mul_sub, hs, Int.mul_ediv_self, ← mul_assoc, he]
  ring

theorem residual_bound (hm : q = M * W) (hM : 0 < M) (E : ℕ)
    (he : (error s X j).natAbs ≤ E) :
    (residual s X j M W).natAbs ≤ n + 1 + E := by
  have hb (x : ℤ) : (x % (M : ℤ)).natAbs ≤ M := by
    have := Int.emod_nonneg x (by omega : (M : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < M)
    omega
  have hs : (∑ i, bit s i * (lift (X.1 i j) % (M : ℤ))).natAbs ≤ n * M := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _ : Fin n, M) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
    cases hi : s i <;> simp [bit, hi, hb]
  apply Nat.le_of_mul_le_mul_left _ hM
  rw [← Int.natAbs_natCast M, ← Int.natAbs_mul, Int.natAbs_natCast, residual_eq s X j hm]
  have hh := Nat.le_mul_of_pos_left E hM
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb _) hs)) he).trans ?_)
  nlinarith

omit [NeZero q] in
theorem rounded_value :
    value (GSWSelfKey.binaryEmbed s) (rounded X j M) =
      (W : ZMod q) * (wraps s X j : ZMod q) + (residual s X j M W : ZMod q) := by
  simp only [value, rounded, dotProduct, residual, Int.cast_sub, Int.cast_mul, Int.cast_sum,
    Int.cast_natCast, bit_cast]
  ring

/-- Coefficients modulo M can be supplied as their canonical representatives.
There is no further smallness condition on the coefficients. -/
structure Rule (M n r : ℕ) where
  offset : ℤ
  linear : Fin n → ℤ
  coeff : Fin r → Fin M

def polynomial (d : Rule M n r) : ℤ :=
  d.offset + (∑ i, bit s i * d.linear i) + ∑ l, (d.coeff l).val * wraps s X l

def fits (d : Rule M n r) (i k : Fin n) : Prop :=
  (M : ℤ) ∣ polynomial s X d + bit s i * bit s k

def compile (W : ℕ) (d : Rule M n r) : Term q n :=
  ((fun i ↦ (W : ZMod q) * (d.linear i : ZMod q)), (W : ZMod q) * (d.offset : ZMod q)) +
    ∑ l, ((d.coeff l).val : ZMod q) • rounded X l M

def total (W : ℕ) (d : Rule M n r) : ℤ :=
  ∑ l, (d.coeff l).val * residual s X l M W

omit [NeZero q] in
def evalLinear (s : Fin n → Bool) : Term q n →ₗ[ZMod q] ZMod q where
  toFun := value (GSWSelfKey.binaryEmbed s)
  map_add' a b := by simp [value, dotProduct_add]; abel
  map_smul' a b := by simp [value, dotProduct_smul, mul_add]

omit [NeZero q] in
theorem compile_value (d : Rule M n r) :
    value (GSWSelfKey.binaryEmbed s) (compile X W d) =
      (W : ZMod q) * (polynomial s X d : ZMod q) + (total s X W d : ZMod q) := by
  change evalLinear s (compile X W d) = _
  have he (x : Term q n) : evalLinear s x = value (GSWSelfKey.binaryEmbed s) x := rfl
  rw [compile, map_add, map_sum]
  simp only [map_smul]
  simp only [he, rounded_value (W := W), smul_eq_mul, polynomial, total, Int.cast_add,
    Int.cast_sum, Int.cast_mul, bit_cast, Int.cast_natCast, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  unfold value dotProduct
  simp only [mul_left_comm (W : ZMod q)]
  ring

theorem total_bound (d : Rule M n r) (hm : q = M * W) (hM : 0 < M) (E : ℕ)
    (he : ∀ l, (error s X l).natAbs ≤ E) :
    (total s X W d).natAbs ≤ r * (M * (n + 1 + E)) := by
  unfold total
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin r, M * (n + 1 + E))
    (Finset.sum_le_sum fun l _ ↦ ?_) (by simp)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (d.coeff l).isLt.le (residual_bound s X l hm hM E (he l))

theorem compile_bound (d : Rule M n r) (hm : q = M * W) (hM : 0 < M)
    (E : ℕ) (he : ∀ l, (error s X l).natAbs ≤ E) (i k : Fin n)
    (h : fits s X d i k) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (compile X W d) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s k)).natAbs ≤
      r * (M * (n + 1 + E)) := by
  have hz : ((W : ZMod q) * ((polynomial s X d : ZMod q) +
      GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s k)) = 0 := by
    have hd : (q : ℤ) ∣ (W : ℤ) * (polynomial s X d + bit s i * bit s k) := by
      rw [show (q : ℤ) = (W : ℤ) * M by exact_mod_cast hm.trans (Nat.mul_comm _ _)]
      exact mul_dvd_mul_left _ h
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, bit_cast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [compile_value, add_right_comm, mul_assoc (W : ZMod q), ← mul_add, hz, zero_add]
  exact (centeredRepr_intCast_natAbs_le _).trans (total_bound s X d hm hM E he)

end FormalProof4FHE.LWE.GSWOneCircular.Carry
