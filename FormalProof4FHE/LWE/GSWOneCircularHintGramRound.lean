import FormalProof4FHE.LWE.GSWOneCircularHintGram

/-! # Absorbing the affine part of a binary quadratic residual before rounding -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram
open Carry Fraction Product

variable {q n r : ℕ} [NeZero q] (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (D : Mixed.Witness n r)
  (R : Fraction.Tensor n) (u v : Fin n) (W : ℕ)

def top (i : Fin n) := 4 * mask X D.quad i + weight R i
def bottom := 4 * body X D.quad.digits + constant R

def output : Term q n :=
  (fun i ↦ ((top X D R i / (4*(q:ℤ)) - Mixed.offset X D i : ℤ) : ZMod q),
    ((bottom X D R / (4*(q:ℤ)) : ℤ) : ZMod q))

def estimate := bottom X D R / (4*(q:ℤ)) +
  (∑ i, bit s i * (top X D R i / (4*(q:ℤ)))) +
  (W:ℤ) * bit s u * bit s v - Mixed.adjust s X D

def loss := bottom X D R % (4*(q:ℤ)) + ∑ i, bit s i * (top X D R i % (4*(q:ℤ)))

omit [NeZero q] in
theorem output_eq (z : ℤ) :
    value (GSWSelfKey.binaryEmbed s) (output X D R) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v =
      ((estimate s X D R u v W - (q:ℤ) * z : ℤ) : ZMod q) := by
  simp only [value, dotProduct, output, estimate, Mixed.adjust, Int.cast_sub, Int.cast_add,
    Int.cast_sum, Int.cast_mul, bit_cast, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    sub_zero, mul_sub, Finset.sum_sub_distrib]
  ring

omit [NeZero q] in
theorem round_identity :
    4*(q:ℤ) * estimate s X D R u v W =
      4*((q:ℤ) * (approx s X D.quad u v W - Mixed.adjust s X D) + discarded s X D.quad) +
        constant R + (∑ i, bit s i * weight R i) - loss s X D R := by
  have h : 4*(q:ℤ) * (∑ i, bit s i * (top X D R i / (4*(q:ℤ)))) =
      4 * (∑ i, bit s i * mask X D.quad i) + (∑ i, bit s i * weight R i) -
        ∑ i, bit s i * (top X D R i % (4*(q:ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Int.mul_ediv_self, top]
    ring
  rw [mul_sub (q:ℤ), Fraction.rounded, estimate, mul_sub, mul_add, mul_add, h, Int.mul_ediv_self, loss,
    bottom]
  ring

theorem loss_le : (loss s X D R).natAbs ≤ 4 * (q + n*q) := by
  have hq := NeZero.pos q
  have hb (a : ℤ) : (a % (4*(q:ℤ))).natAbs ≤ 4*q := by
    have := Int.emod_nonneg a (by omega : 4*(q:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by omega : 0 < 4*(q:ℤ))
    omega
  rw [Nat.mul_add, Nat.mul_left_comm 4 n]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hb _) ?_)
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin n, 4*q) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  cases h : s i <;> simp [bit, h, hb]

theorem identity (he : form s (Mixed.residual X D u v W) = form s R) :
    ∃ z : ℤ, 4*(q:ℤ) * (estimate s X D R u v W - (q:ℤ)*z) =
      4 * (remSum s X D.quad.digits - (q:ℤ) * Mixed.contract s D (error s X)) -
        signed s R - loss s X D R := by
  obtain ⟨z,hz⟩ := Mixed.combined s X D u v W
  rw [he] at hz
  refine ⟨z, ?_⟩
  rw [mul_sub, round_identity]
  linear_combination 4 * hz - center s R

def Valid (q d E T : ℕ) : Prop :=
  4 * (q * ((∑ t, charge n E (D.quad.digits t)) + Mixed.cost D E)) +
    bound d R + 4 * (q + n*q) ≤ 4*q*T

theorem correct_of_signed (B E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E)
    (hr : form s (Mixed.residual X D u v W) = form s R) (hs : (signed s R).natAbs ≤ B)
    (hp : 4 * (q * ((∑ t, charge n E (D.quad.digits t)) + Mixed.cost D E)) +
      B + 4 * (q + n*q) ≤ 4*q*T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (output X D R) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T := by
  obtain ⟨z,hz⟩ := identity s X D R u v W hr
  rw [output_eq s X D R u v W z]
  refine (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*q from Nat.mul_pos (by decide) (NeZero.pos q))
  have hg := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, show (4:ℤ).natAbs = 4 by decide] at hg
  rw [hg]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add ?_ hs))
    (loss_le s X D R)).trans hp)
  rw [Int.natAbs_mul, show (4:ℤ).natAbs = 4 by decide, Nat.mul_add q]
  refine Nat.mul_le_mul_left 4 ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    (remSum_bound s X D.quad.digits E he) ?_))
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Mixed.cost_bound s X D E he)

theorem correct (d E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E)
    (hr : form s (Mixed.residual X D u v W) = form s R) (hp : Valid (q := q) D R d E T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (output X D R) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v)).natAbs ≤ T := by
  exact correct_of_signed s X D R u v W _ E T he hr (sound s R d) hp

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram
