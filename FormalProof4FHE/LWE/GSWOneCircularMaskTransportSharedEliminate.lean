import FormalProof4FHE.LWE.GSWOneCircularMaskTransportSharedCertificate

/-! # Removing one star of pair equations without division modulo q -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open Mixed.Normal

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ) (t : Fin n) (x : ℤ)

def sym (i j : Fin n) := raw X D u v W i j + raw X D u v W j i

def potential (i : Fin n) := if i = t then x else -sym X D u v W i t - x

def adjusted (i j : Fin n) := raw X D u v W i j + potential X D u v W t x i

def eliminate : Hint.Equation.Certificate n r :=
  let R := adjusted X D u v W t x
  ⟨⟨⟨D.digits, fun i ↦ R i i, fun i j ↦ if i < j then -R j i else 0,
    fun i j ↦ if i < j then shiftBy q (R i j + R j i) else 0⟩, D.B⟩,
    potential X D u v W t x⟩

def reduced (i j : Fin n) :=
  sym X D u v W i j - sym X D u v W i t - sym X D u v W j t

def upper : Fraction.Tensor n := fun i j ↦
  if i < j ∧ i ≠ t ∧ j ≠ t then center q (reduced X D u v W t i j - 2*x) else 0

omit [NeZero q] in
theorem sum_eq (i j : Fin n) (h : i < j) :
    adjusted X D u v W t x i j + adjusted X D u v W t x j i =
    if i ≠ t ∧ j ≠ t then reduced X D u v W t i j - 2*x else 0 := by
  unfold adjusted potential reduced sym
  by_cases hi : i = t
  · subst i
    simp only [ite_true, ne_eq, not_true_eq_false, false_and, ite_false, h.ne']
    ring
  by_cases hj : j = t
  · subst j
    simp only [ite_true, ne_eq, not_true_eq_false, and_false, ite_false, h.ne]
    ring
  simp only [hi,hj,ite_false,ne_eq,not_false_eq_true,true_and,ite_true]
  ring

theorem normal (i j : Fin n) :
    remainder X (eliminate X D u v W t x) u v W i j =
      if i < j then center q (adjusted X D u v W t x i j + adjusted X D u v W t x j i) else 0 := by
  simp only [remainder, Mixed.residual, Fraction.delta, eliminate]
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

theorem exact :
    remainder X (eliminate X D u v W t x) u v W = upper X D u v W t x := by
  funext i j
  rw [normal,upper]
  by_cases h : i < j
  · rw [ite_eq_left h, sum_eq X D u v W t x i j h]
    simp only [h, true_and]
    split
    · rfl
    · have he := TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q^2) 0
      simpa [center] using he
  simp [h]

theorem cost_iff (d E T : ℕ) :
    Valid X (eliminate X D u v W t x) u v W d E T ↔
      4 * (q * ((∑ a, Fraction.charge n E (D.digits a)) +
        ∑ i, ∑ a, (D.B i a).natAbs * E)) +
        Hint.Gram.bound d (upper X D u v W t x) + 4 * (q + n*q) ≤ 4*q*T := by
  rw [Valid, exact]
  rfl

def tune (i j : Fin n) := reduced X D u v W t i j / 2

theorem tune_le (i j : Fin n) :
    (upper X D u v W t (tune X D u v W t i j) i j).natAbs ≤ 1 := by
  rw [upper]
  split
  · unfold center tune
    refine (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _).trans ?_
    omega
  · simp

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
