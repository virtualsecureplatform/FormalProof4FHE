import FormalProof4FHE.LWE.GSWOneCircularHintFamily
import FormalProof4FHE.LWE.GSWOneCircularMixed

/-! # Unrestricted integer multipliers for one exact helper equation -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
open Carry Fraction Product

structure Certificate (n r : ℕ) where
  mixed : Mixed.Witness n r
  multiplier : Fin n → ℤ

variable {q n r : ℕ} [NeZero q] (l : Fin r) (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (C : Certificate n r) (u v : Fin n) (W : ℕ)

def substitute (C : Certificate n r) (z : ℤ) : Mixed.Witness n r :=
  { C.mixed with quad := { C.mixed.quad with
      diag := fun i ↦ C.mixed.quad.diag i - C.multiplier i * z } }

def remainder : Fraction.Tensor n := fun i j ↦
  Mixed.residual X C.mixed u v W i j + C.multiplier i * lift (X.1 j l)

omit [NeZero q] in
theorem substitute_entry (z : ℤ) (i j : Fin n) :
    Mixed.residual X (substitute C z) u v W i j =
    Mixed.residual X C.mixed u v W i j + if i = j then C.multiplier i * z else 0 := by
  simp only [Mixed.residual, delta, substitute]
  split_ifs <;> ring

omit [NeZero q] in
theorem substitute_form :
    form s (Mixed.residual X (substitute C (lin s X l)) u v W) =
    form s (remainder l X C u v W) := by
  have hb (i : Fin n) : bit s i * bit s i = bit s i := by
    cases h : s i <;> simp [bit, h]
  simp only [form, substitute_entry, remainder, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hb, lin,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

def Valid (E T : ℕ) : Prop :=
  q * ((∑ t, charge n E (C.mixed.quad.digits t)) + Mixed.cost C.mixed E) +
    (∑ i, ∑ j, (remainder l X C u v W i j).natAbs) + (q + n*q) ≤ q*T

omit [NeZero q] in
theorem zero_multiplier (D : Mixed.Witness n r) (E T : ℕ) :
    Valid l X ⟨D,0⟩ u v W E T ↔ Mixed.Valid X D u v W E T := by
  simp [Valid, Mixed.Valid, remainder]

theorem correct (E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E)
    (hp : Valid l X C u v W E T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s)
      (Mixed.output X (substitute C (lin s X l))) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T := by
  apply Mixed.correct_of_form s X _ u v W E T he
  rw [substitute_form]
  exact (Nat.add_le_add_right (Nat.add_le_add_left (form_bound s _) _) _).trans hp

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
