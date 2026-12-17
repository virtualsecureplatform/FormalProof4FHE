import FormalProof4FHE.LWE.GSWOneCircularMixedFamily

/-! # Exact minimization over the diagonal, skew and modulus shifts -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
open Fraction Carry TFHE.NoiseBounds

structure Data (n r : ℕ) where
  digits : Fraction.Table r
  B : Fin n → Fin r → ℤ

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ)

def forget (C : Witness n r) : Data n r := ⟨C.quad.digits, C.B⟩

def raw : Fraction.Tensor n := fun i j ↦
  tensor X D.digits i j - (if i = u ∧ j = v then (q:ℤ)*W else 0) +
    (q:ℤ) * ∑ a, D.B i a * lift (X.1 j a)

def center (q : ℕ) [NeZero q] (a : ℤ) :=
  LatticeCrypto.centeredRepr (a : ZMod (q^2))

def shiftBy (q : ℕ) [NeZero q] (a : ℤ) :=
  (a - center q a) / (q:ℤ)^2

theorem reconstruct (a : ℤ) :
    (q:ℤ)^2 * shiftBy q a = a - center q a := by
  unfold shiftBy
  apply Int.mul_ediv_cancel_of_dvd
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [center, Int.cast_sub, ← LatticeCrypto.centeredRepr_intCast, sub_self]

def finish : Witness n r :=
  let R := raw X D u v W
  ⟨⟨D.digits, fun i ↦ R i i, fun i j ↦ if i < j then -R j i else 0,
      fun i j ↦ if i < j then shiftBy q (R i j + R j i) else 0⟩, D.B⟩

def pairError (i j : Fin n) :=
  if i < j then center q (raw X D u v W i j + raw X D u v W j i) else 0

theorem exact_residual (i j : Fin n) :
    residual X (finish X D u v W) u v W i j = pairError X D u v W i j := by
  simp only [residual, delta, finish, pairError]
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h, ite_eq_left h, reconstruct]
    unfold raw
    ring
  · subst j
    simp only [ite_true, lt_self_iff_false, ite_false, raw]
    ring
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le)]
    unfold raw
    ring

theorem pair_min (C : Witness n r) (i j : Fin n) (h : i < j) :
    (pairError X (forget C) u v W i j).natAbs ≤
      (residual X C u v W i j).natAbs + (residual X C u v W j i).natAbs := by
  let R := residual X C u v W
  have he : ((raw X (forget C) u v W i j + raw X (forget C) u v W j i : ℤ) : ZMod (q^2)) =
      ((R i j + R j i : ℤ) : ZMod (q^2)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨C.quad.shift i j + C.quad.shift j i, ?_⟩
    simp only [R, residual, raw, forget, delta, ite_eq_right h.ne, ite_eq_right h.ne', Nat.cast_pow]
    ring
  rw [pairError, ite_eq_left h, center, he]
  exact (centeredRepr_intCast_natAbs_le _).trans (Int.natAbs_add_le _ _)

theorem pair_sum_le {m : ℕ} (f g : Fin m → Fin m → ℕ)
    (h : ∀ i j, f i j + f j i ≤ g i j + g j i) :
    (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h i j
  simp only [Finset.sum_add_distrib] at ht
  rw [Finset.sum_comm (f := fun i j ↦ f j i), Finset.sum_comm (f := fun i j ↦ g j i)] at ht
  omega

theorem minimal (C : Witness n r) :
    (∑ i, ∑ j, (pairError X (forget C) u v W i j).natAbs) ≤
      ∑ i, ∑ j, (residual X C u v W i j).natAbs := by
  apply pair_sum_le
  intro i j
  have hz (a b : Fin n) (h : b ≤ a) : pairError X (forget C) u v W a b = 0 :=
    ite_eq_right (not_lt.mpr h)
  rcases lt_trichotomy i j with h|h|h
  · rw [hz j i h.le, Int.natAbs_zero, add_zero]
    exact pair_min X u v W C i j h
  · subst j
    simp [pairError]
  · rw [hz i j h.le, Int.natAbs_zero, zero_add, add_comm]
    exact pair_min X u v W C j i h

def score (E : ℕ) :=
  q * ((∑ t, charge n E (D.digits t)) + ∑ i, ∑ a, (D.B i a).natAbs * E) +
    (∑ i, ∑ j, (pairError X D u v W i j).natAbs) + (q + n*q)

theorem finish_iff (E T : ℕ) :
    Valid X (finish X D u v W) u v W E T ↔ score X D u v W E ≤ q*T := by
  simp only [Valid, exact_residual]
  rfl

theorem optimal (E T : ℕ) :
    score X D u v W E ≤ q*T ↔
      ∃ C, forget C = D ∧ Valid X C u v W E T := by
  constructor
  · exact fun h ↦ ⟨finish X D u v W,rfl,(finish_iff X D u v W E T).mpr h⟩
  · rintro ⟨C,rfl,h⟩
    exact (Nat.add_le_add_right (Nat.add_le_add_left (minimal X u v W C) _) _).trans h

end FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
