import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverBlocks

/-! # Combining linear helper equations with two-digit products before rounding -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed
open Carry Fraction Product TFHE.NoiseBounds

structure Witness (n r : ℕ) where
  quad : Certificate n r
  B : Fin n → Fin r → ℤ

variable {q n r : ℕ} [NeZero q] (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (C : Witness n r) (u v : Fin n) (W : ℕ)

def residual : Fraction.Tensor n := fun i j ↦
  delta X C.quad u v W i j + (q:ℤ) * ∑ a, C.B i a * lift (X.1 j a)

def offset (i : Fin n) := ∑ a, C.B i a * lift (X.2 a)

def output : Term q n :=
  (fun i ↦ (correction X C.quad).1 i - (offset X C i : ZMod q), (correction X C.quad).2)

def adjust := ∑ i, bit s i * offset X C i

def contract (f : Fin r → ℤ) := ∑ i, bit s i * ∑ a, C.B i a * f a

theorem contract_eq :
    (q:ℤ) * (contract s C (wraps s X)) =
      contract s C (lin s X) - adjust s X C + contract s C (error s X) := by
  unfold contract adjust offset
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, ← mul_sub, ← mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply congrArg
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm, exact_wraps]
  unfold numerator lin
  ring

omit [NeZero q] in
theorem residual_form :
    form s (residual X C u v W) =
      form s (delta X C.quad u v W) + (q:ℤ) * contract s C (lin s X) := by
  simp only [form, residual, mul_add, Finset.sum_add_distrib, contract, lin, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem combined :
    ∃ z : ℤ, (q:ℤ) * (approx s X C.quad u v W - adjust s X C - (q:ℤ) * z) =
      remSum s X C.quad.digits - (q:ℤ) * contract s C (error s X) -
      form s (residual X C u v W) - discarded s X C.quad := by
  obtain ⟨z,hz⟩ := identity s X C.quad u v W
  refine ⟨z + contract s C (wraps s X), ?_⟩
  rw [residual_form]
  linear_combination hz - (q:ℤ) * contract_eq s X C

def cost (C : Witness n r) (E : ℕ) := ∑ i, ∑ a, (C.B i a).natAbs * E

omit [NeZero q] in
theorem cost_bound (E : ℕ) (he : ∀ a, (error s X a).natAbs ≤ E) :
    (contract s C (error s X)).natAbs ≤ cost C E := by
  unfold contract cost
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  cases h : s i
  · simp [bit, h]
  simp only [bit, h, ite_true, one_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (he a)

def Valid (E T : ℕ) : Prop :=
  q * ((∑ t, charge n E (C.quad.digits t)) + cost C E) +
    (∑ i, ∑ j, (residual X C u v W i j).natAbs) + (q + n*q) ≤ q*T

omit [NeZero q] in
theorem extends_fraction (D : Certificate n r) (E T : ℕ) :
    Valid X ⟨D,0⟩ u v W E T ↔ Pass X D u v W E T := by
  simp [Valid, Pass, cost, residual]

theorem correct_of_form (E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E)
    (hp : q * ((∑ t, charge n E (C.quad.digits t)) + cost C E) +
      (form s (residual X C u v W)).natAbs + (q + n*q) ≤ q*T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (output X C) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T := by
  obtain ⟨z, hz⟩ := combined s X C u v W
  have heq : value (GSWSelfKey.binaryEmbed s) (output X C) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v =
      ((approx s X C.quad u v W - adjust s X C - (q : ℤ) * z : ℤ) : ZMod q) := by
    simp only [value, dotProduct, output, correction, approx, adjust, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_sum, bit_cast, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      sub_zero, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos q)
  have hg := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hg
  rw [hg]
  rw [Nat.mul_add q] at hp
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
        (remSum_bound s X C.quad.digits E he) ?_))
      le_rfl)) (discard_bound s X C.quad)).trans hp)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (cost_bound s X C E he)

theorem correct (E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E)
    (hp : Valid X C u v W E T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (output X C) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T := by
  apply correct_of_form s X C u v W E T he
  exact (Nat.add_le_add_right (Nat.add_le_add_left (form_bound s _) _) _).trans hp

end FormalProof4FHE.LWE.GSWOneCircular.Mixed
