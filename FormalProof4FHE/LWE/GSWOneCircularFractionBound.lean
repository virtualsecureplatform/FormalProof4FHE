import FormalProof4FHE.LWE.GSWOneCircularFraction

/-! # Public certificate and rounding for a two-digit quadratic correction -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Fraction
open Carry Product TFHE.NoiseBounds

structure Certificate (n r : ℕ) where
  digits : Table r
  diag : Fin n → ℤ
  skew : Tensor n
  shift : Tensor n

variable {q n r : ℕ} [NeZero q] (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (C : Certificate n r) (u v : Fin n) (W : ℕ)

def delta : Tensor n := fun i j ↦
  tensor X C.digits i j - (if i = u ∧ j = v then (q : ℤ) * W else 0) -
    (if i = j then C.diag i else 0) - (C.skew i j - C.skew j i) - (q : ℤ)^2 * C.shift i j

def mask (i : Fin n) := C.diag i - linear X C.digits i

def correction : Term q n :=
  (fun i ↦ ((mask X C i / (q : ℤ) : ℤ) : ZMod q),
    ((body X C.digits / (q : ℤ) : ℤ) : ZMod q))

def approx := body X C.digits / (q : ℤ) + (∑ i, bit s i * (mask X C i / (q : ℤ))) +
    (W : ℤ) * bit s u * bit s v

def discarded := body X C.digits % (q : ℤ) + ∑ i, bit s i * (mask X C i % (q : ℤ))

omit [NeZero q] in
theorem delta_form :
    form s (delta X C u v W) =
    form s (tensor X C.digits) - bit s u * bit s v * ((q : ℤ) * W) -
      (∑ i, bit s i * C.diag i) - (q : ℤ)^2 * form s C.shift := by
  have hsk : (∑ i, ∑ j, bit s i * bit s j * C.skew i j) =
      ∑ i, ∑ j, bit s i * bit s j * C.skew j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (bit s j)]
  have hb (i : Fin n) : bit s i * bit s i = bit s i := by
    cases h : s i <;> simp [bit, h]
  have ht (i j : Fin n) : bit s i * bit s j * ((q : ℤ)^2 * C.shift i j) =
      (q : ℤ)^2 * (bit s i * bit s j * C.shift i j) := by ring
  simp only [form, delta, mul_sub, Finset.sum_sub_distrib, hsk, sub_self, sub_zero,
    ht, Finset.mul_sum, ite_and, mul_ite, mul_zero]
  simp [hb]

omit [NeZero q] in
theorem rounded :
    (q : ℤ) * approx s X C u v W =
      body X C.digits + (∑ i, bit s i * mask X C i) +
      (q : ℤ) * W * bit s u * bit s v - discarded s X C := by
  have h : (q : ℤ) * (∑ i, bit s i * (mask X C i / (q : ℤ))) =
      (∑ i, bit s i * mask X C i) - ∑ i, bit s i * (mask X C i % (q : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, Int.mul_ediv_self, mul_sub]
  unfold approx discarded
  rw [mul_add, mul_add, h, Int.mul_ediv_self]
  ring

theorem identity :
    ∃ z : ℤ, (q : ℤ) * (approx s X C u v W - (q : ℤ) * z) =
      remSum s X C.digits - form s (delta X C u v W) - discarded s X C := by
  obtain ⟨z, hz⟩ := expansion s X C.digits
  refine ⟨z - form s C.shift, ?_⟩
  rw [mul_sub, rounded, delta_form]
  simp only [mask, mul_sub, Finset.sum_sub_distrib]
  linear_combination hz

theorem discard_bound : (discarded s X C).natAbs ≤ q + n * q := by
  have hq : 0 < q := NeZero.pos q
  have hb (x : ℤ) : (x % (q : ℤ)).natAbs ≤ q := by
    have := Int.emod_nonneg x (by omega : (q : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < q)
    omega
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hb _) ?_)
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin n, q) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  cases h : s i <;> simp [bit, h, hb]

theorem form_bound (U : Tensor n) : (form s U).natAbs ≤ ∑ i, ∑ j, (U i j).natAbs := by
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  cases h : s i <;> cases g : s j <;> simp [bit, h, g]

def Pass (E T : ℕ) : Prop :=
  q * (∑ t, charge n E (C.digits t)) + (∑ i, ∑ j, (delta X C u v W i j).natAbs) +
    (q + n * q) ≤ q * T

theorem correct (E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E) (hp : Pass X C u v W E T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (correction X C) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T := by
  obtain ⟨z, hz⟩ := identity s X C u v W
  have heq : value (GSWSelfKey.binaryEmbed s) (correction X C) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v =
      ((approx s X C u v W - (q : ℤ) * z : ℤ) : ZMod q) := by
    simp only [value, dotProduct, correction, approx, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_sum, bit_cast, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  rw [heq]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos q)
  have hg := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hg
  rw [hg]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (remSum_bound s X C.digits E he)
      (form_bound s _))) (discard_bound s X C)).trans hp)

end FormalProof4FHE.LWE.GSWOneCircular.Fraction
