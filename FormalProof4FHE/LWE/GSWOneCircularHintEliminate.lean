import FormalProof4FHE.LWE.GSWOneCircularHintColumn
import FormalProof4FHE.LWE.GSWOneCircularMixedNormal

/-! # Eliminating all residuals incident to one coordinate -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
open Carry Mixed.Normal

variable {q n r : ℕ} [NeZero q] (l : Fin r)
  (X : BatchTranscript (ZMod q) n r) (D : Data n r) (u v : Fin n) (W : ℕ)

def entry (i : Fin n) : ZMod (q^2) := (lift (X.1 i l) : ZMod (q^2))

def cross (i j : Fin n) : ZMod (q^2) :=
  ((raw X D u v W i j + raw X D u v W j i : ℤ) : ZMod (q^2))

variable (p : Fin n) (x : ZMod (q^2))

def factor (i : Fin n) : ZMod (q^2) :=
  if i = p then x else
    -(cross X D u v W p i + x * entry l X i) * (entry l X p)⁻¹

def adjusted (i j : Fin n) :=
  raw X D u v W i j + (factor l X D u v W p x i).val * lift (X.1 j l)

def eliminate : Certificate n r :=
  let R := adjusted l X D u v W p x
  ⟨⟨⟨D.digits, fun i ↦ R i i, fun i j ↦ if i < j then -R j i else 0,
      fun i j ↦ if i < j then shiftBy q (R i j + R j i) else 0⟩, D.B⟩,
    fun i ↦ (factor l X D u v W p x i).val⟩

def reduced (i j : Fin n) : ℤ :=
  if i < j then center q (adjusted l X D u v W p x i j + adjusted l X D u v W p x j i)
  else 0

theorem residual_eq (i j : Fin n) :
    remainder l X (eliminate l X D u v W p x) u v W i j = reduced l X D u v W p x i j := by
  simp only [remainder, Mixed.residual, Fraction.delta, eliminate, reduced]
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      ite_eq_left h, reconstruct]
    unfold adjusted raw
    ring
  · subst j
    simp only [ite_true, lt_self_iff_false, ite_false, adjusted, raw]
    ring
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le)]
    unfold adjusted raw
    ring

theorem adjusted_sum (i j : Fin n) :
    ((adjusted l X D u v W p x i j + adjusted l X D u v W p x j i : ℤ) : ZMod (q^2)) =
      cross X D u v W i j + factor l X D u v W p x i * entry l X j +
        factor l X D u v W p x j * entry l X i := by
  simp only [adjusted, cross, entry, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  ring

theorem cancel (hp : IsUnit (entry l X p)) (i : Fin n) (hi : i ≠ p) :
    center q (adjusted l X D u v W p x p i + adjusted l X D u v W p x i p) = 0 := by
  rw [center, adjusted_sum]
  simp only [factor, ite_true, ite_eq_right hi, mul_assoc, ZMod.inv_mul_of_unit _ hp,
    mul_one, add_neg_cancel]
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (by
    simpa only [Nat.cast_zero] using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le
      (q := q^2) 0))

def rest (i j : Fin n) :=
  if i = p ∨ j = p then 0 else (reduced l X D u v W p x i j).natAbs

theorem remaining_cost (hp : IsUnit (entry l X p)) (i j : Fin n) :
    (remainder l X (eliminate l X D u v W p x) u v W i j).natAbs = rest l X D u v W p x i j := by
  rw [residual_eq, rest]
  split
  next h =>
    rw [reduced]
    split
    next hij =>
      rcases h with rfl|rfl
      · rw [cancel _ _ _ _ _ _ _ _ hp _ hij.ne', Int.natAbs_zero]
      · rw [add_comm, cancel _ _ _ _ _ _ _ _ hp _ hij.ne, Int.natAbs_zero]
    next => rfl
  next => rfl

theorem valid_iff (hp : IsUnit (entry l X p)) (E T : ℕ) :
    Valid l X (eliminate l X D u v W p x) u v W E T ↔
    q * ((∑ t, Fraction.charge n E (D.digits t)) + ∑ i, ∑ a, (D.B i a).natAbs * E) +
      (∑ i, ∑ j, rest l X D u v W p x i j) + (q + n*q) ≤ q*T := by
  simp only [Valid, remaining_cost l X D u v W p x hp]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
