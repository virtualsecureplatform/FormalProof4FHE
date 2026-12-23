import FormalProof4FHE.LWE.GSWOneCircularHintLineFamily
import FormalProof4FHE.LWE.GSWOneCircularMixed

/-! # A common unrestricted left factor in the linear correction matrices -/

open Matrix
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank
open Product Mixed Carry Fraction TFHE.NoiseBounds

variable {q n r : ℕ} [NeZero q] (s : Fin n → Bool)
  (X : BatchTranscript (ZMod q) n r) (C : Witness n r) (u v : Fin n) (W : ℕ)
  (a : Fin n → ℤ) (d : Fin r → ℤ)

def extend (C : Witness n r) (a : Fin n → ℤ) (d : Fin r → ℤ) : Witness n r :=
  { C with B := fun i j ↦ C.B i j + a i * d j }

def scalar := ∑ i, bit s i * a i

def drift := ∑ j, d j * error s X j

def slope : Term q n :=
  (fun i ↦ -∑ j, (d j : ZMod q) * X.1 i j, ∑ j, (d j : ZMod q) * X.2 j)

omit [NeZero q] in
theorem slope_value :
    value (GSWSelfKey.binaryEmbed s) (slope X d) = (drift s X d : ZMod q) := by
  simp only [value, slope, dotProduct, drift, error, Int.cast_sum, Int.cast_mul,
    ← LatticeCrypto.centeredRepr_intCast, mul_add, Finset.sum_add_distrib, vecMul,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, sub_eq_add_neg]
  apply congrArg (_ + ·)
  apply congrArg Neg.neg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [NeZero q] in
theorem drift_bound (E : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E) :
    (drift s X d).natAbs ≤ ∑ j, (d j).natAbs * E := by
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (he j)

omit [NeZero q] in
theorem separate :
    contract s (extend C a d) (error s X) =
      contract s C (error s X) + scalar s a * drift s X d := by
  simp only [contract, extend, add_mul, Finset.sum_add_distrib, mul_add, scalar,
    drift, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact congrArg (_ + ·) Finset.sum_comm

def Valid (E T : ℕ) : Prop :=
  q * ((∑ t, charge n E (C.quad.digits t)) + cost C E) +
    (∑ i, ∑ j, (residual X (extend C a d) u v W i j).natAbs) + (q + n*q) ≤ q*T

theorem correct (E T : ℕ) (he : ∀ j, (error s X j).natAbs ≤ E)
    (hp : Valid X C u v W a d E T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed s) (output X (extend C a d)) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v +
      (scalar s a : ZMod q) * value (GSWSelfKey.binaryEmbed s) (slope X d))).natAbs ≤ T := by
  obtain ⟨z, hz⟩ := combined s X (extend C a d) u v W
  rw [separate] at hz
  have hid : (q:ℤ) * (approx s X C.quad u v W - adjust s X (extend C a d) - (q:ℤ)*z +
      scalar s a * drift s X d) =
      remSum s X C.quad.digits - (q:ℤ) * contract s C (error s X) -
      form s (residual X (extend C a d) u v W) - discarded s X C.quad := by
    change (q:ℤ) * (approx s X C.quad u v W - adjust s X (extend C a d) - (q:ℤ)*z) =
      remSum s X C.quad.digits - (q:ℤ) * (contract s C (error s X) + scalar s a * drift s X d) -
      form s (residual X (extend C a d) u v W) - discarded s X C.quad at hz
    linear_combination hz
  have heq : value (GSWSelfKey.binaryEmbed s) (output X (extend C a d)) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s u * GSWSelfKey.binaryEmbed s v +
      (scalar s a : ZMod q) * value (GSWSelfKey.binaryEmbed s) (slope X d) =
      ((approx s X C.quad u v W - adjust s X (extend C a d) - (q : ℤ) * z + scalar s a * drift s X d : ℤ) : ZMod q) := by
    rw [slope_value]
    simp only [extend, value, dotProduct, output, correction, approx, adjust, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_sum, bit_cast, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      sub_zero, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos q)
  have hg := congrArg Int.natAbs hid
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hg
  rw [hg]
  unfold Valid at hp
  rw [Nat.mul_add q] at hp
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
        (remSum_bound s X C.quad.digits E he) ?_))
      (form_bound s _))) (discard_bound s X C.quad)).trans hp)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (cost_bound s X C E he)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank
