import FormalProof4FHE.LWE.GSWOneCircularCarryFamily

/-! # Two digits for quadratic correction

Use coefficients H + L/q on products of lifted helper equations. All
public arithmetic before the last rounding takes place over the integers.
The low digit incurs a wrap times error cost, while the high digit only
multiplies the product of the errors. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Fraction
open Carry Product TFHE.NoiseBounds

structure Digit where
  high : ℤ
  low : ℤ

def coeff (q : ℕ) (d : Digit) := (q : ℤ) * d.high + d.low

def charge (n E : ℕ) (d : Digit) :=
  d.high.natAbs * (E * E) + d.low.natAbs * (E * E + 2 * (n + 1 + E) * E)

variable {q n r : ℕ} [NeZero q]
variable (s : Fin n → Bool) (X : BatchTranscript (ZMod q) n r)

def lin (j : Fin r) := ∑ i, bit s i * lift (X.1 i j)

theorem wrap_bound (j : Fin r) (E : ℕ) (he : (error s X j).natAbs ≤ E) :
    (wraps s X j).natAbs ≤ n + 1 + E := by
  have hq : 0 < q := NeZero.pos q
  have hl (a : ZMod q) : (lift a).natAbs ≤ q := by simpa only [lift, Int.natAbs_natCast] using a.val_lt.le
  have ha : (lin s X j).natAbs ≤ n * q := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _ : Fin n, q) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
    cases hi : s i <;> simp [bit, hi, hl]
  apply Nat.le_of_mul_le_mul_left _ hq
  have hw := congrArg Int.natAbs (exact_wraps s X j)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hw
  rw [hw]
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add ha (hl _))) he).trans ?_)
  nlinarith

def remTerm {q : ℕ} (d : Digit) (a b x y : ℤ) :=
  (q : ℤ) * d.high * (x * y) + d.low * (x * y - (q : ℤ) * (a * y + b * x))

def multiple {q : ℕ} (d : Digit) (a b x y : ℤ) :=
  coeff q d * a * b - d.high * (a * y + b * x)

theorem expand (d : Digit) (j k : Fin r) :
    coeff q d * ((lin s X j - lift (X.2 j)) * (lin s X k - lift (X.2 k))) =
    (q : ℤ)^2 * multiple (q := q) d (wraps s X j) (wraps s X k) (error s X j) (error s X k) +
      remTerm (q := q) d (wraps s X j) (wraps s X k) (error s X j) (error s X k) := by
  have h (i : Fin r) : lin s X i - lift (X.2 i) = (q : ℤ) * wraps s X i - error s X i := by
    rw [exact_wraps, numerator, lin, add_sub_cancel_right]
  rw [h, h]
  unfold multiple remTerm coeff
  ring

theorem rem_bound (d : Digit) (j k : Fin r) (E : ℕ)
    (he : ∀ i, (error s X i).natAbs ≤ E) :
    (remTerm (q := q) d (wraps s X j) (wraps s X k) (error s X j) (error s X k)).natAbs ≤
      q * charge n E d := by
  have hp := Nat.mul_le_mul (he j) (he k)
  have hc := Nat.add_le_add (Nat.mul_le_mul (wrap_bound s X j E (he j)) (he k))
    (Nat.mul_le_mul (wrap_bound s X k E (he k)) (he j))
  have hq : 0 < q := NeZero.pos q
  unfold remTerm charge
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
  · rw [Int.natAbs_mul, Nat.mul_left_comm q]
    apply Nat.mul_le_mul_left
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · rw [Int.natAbs_mul]
      exact hp.trans (Nat.le_mul_of_pos_left _ hq)
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      apply Nat.mul_le_mul_left
      refine (Int.natAbs_add_le _ _).trans ?_
      simp only [Int.natAbs_mul]
      exact hc.trans (by ring_nf; exact le_rfl)

abbrev Index (r : ℕ) := Fin r × Fin r
abbrev Table (r : ℕ) := Index r → Digit
abbrev Tensor (n : ℕ) := Fin n → Fin n → ℤ

def form (U : Tensor n) := ∑ i, ∑ j, bit s i * bit s j * U i j

variable (D : Table r)

def tensor : Tensor n := fun i j ↦
  ∑ t, coeff q (D t) * (lift (X.1 i t.1) * lift (X.1 j t.2))

def body := ∑ t, coeff q (D t) * (lift (X.2 t.1) * lift (X.2 t.2))

def linear (i : Fin n) := ∑ t, coeff q (D t) *
  (lift (X.1 i t.1) * lift (X.2 t.2) + lift (X.1 i t.2) * lift (X.2 t.1))

def remSum := ∑ t, remTerm (q := q) (D t)
  (wraps s X t.1) (wraps s X t.2) (error s X t.1) (error s X t.2)

omit [NeZero q] in
theorem form_tensor :
    form s (tensor X D) = ∑ t, coeff q (D t) * (lin s X t.1 * lin s X t.2) := by
  unfold form tensor lin
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [show ∀ i, (∑ j, ∑ t, bit s i * bit s j *
    (coeff q (D t) * (lift (X.1 i t.1) * lift (X.1 j t.2)))) =
    ∑ t, ∑ j, bit s i * bit s j *
    (coeff q (D t) * (lift (X.1 i t.1) * lift (X.1 j t.2))) from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem expansion :
    ∃ z : ℤ, body X D - (∑ i, bit s i * linear X D i) + form s (tensor X D) =
      (q : ℤ)^2 * z + remSum s X D := by
  refine ⟨∑ t, multiple (q := q) (D t)
    (wraps s X t.1) (wraps s X t.2) (error s X t.1) (error s X t.2), ?_⟩
  rw [form_tensor, body, remSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [linear, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i t ↦ bit s i * (coeff q (D t) *
    (lift (X.1 i t.1) * lift (X.2 t.2) + lift (X.1 i t.2) * lift (X.2 t.1)))),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← expand]
  have hl : (∑ i, bit s i * (coeff q (D t) *
      (lift (X.1 i t.1) * lift (X.2 t.2) + lift (X.1 i t.2) * lift (X.2 t.1)))) =
      coeff q (D t) * (lin s X t.1 * lift (X.2 t.2) + lin s X t.2 * lift (X.2 t.1)) := by
    simp only [lin, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl]
  ring

theorem remSum_bound (E : ℕ) (he : ∀ i, (error s X i).natAbs ≤ E) :
    (remSum s X D).natAbs ≤ q * ∑ t, charge n E (D t) := by
  rw [Finset.mul_sum]
  exact (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦
    rem_bound s X (D t) t.1 t.2 E he)

end FormalProof4FHE.LWE.GSWOneCircular.Fraction
