import FormalProof4FHE.LWE.GSWOneCircularHintEliminate

/-! # Using the last free multiplier without inverting two -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
open Mixed.Normal

variable {q n r : ℕ} [NeZero q] (l : Fin r)
  (X : BatchTranscript (ZMod q) n r) (D : Data n r) (u v : Fin n) (W : ℕ)
  (p i j : Fin n)

def slope := (entry l X p)⁻¹ * entry l X i * entry l X j

def intercept : ZMod (q^2) :=
  ((adjusted l X D u v W p 0 i j + adjusted l X D u v W p 0 j i : ℤ) : ZMod (q^2))

theorem dependence (hi : i ≠ p) (hj : j ≠ p) (x : ZMod (q^2)) :
    ((adjusted l X D u v W p x i j + adjusted l X D u v W p x j i : ℤ) : ZMod (q^2)) =
      intercept l X D u v W p i j - 2 * x * slope l X p i j := by
  rw [intercept, adjusted_sum, adjusted_sum]
  simp only [factor, ite_eq_right hi, ite_eq_right hj, slope]
  ring

def tune : ZMod (q^2) :=
  (((intercept l X D u v W p i j).val / 2 : ℕ) : ZMod (q^2)) * (slope l X p i j)⁻¹

theorem tuned_residue (hi : i ≠ p) (hj : j ≠ p) (hs : IsUnit (slope l X p i j)) :
    let x := tune l X D u v W p i j
    ((adjusted l X D u v W p x i j + adjusted l X D u v W p x j i : ℤ) : ZMod (q^2)) =
      (((intercept l X D u v W p i j).val % 2 : ℕ) : ZMod (q^2)) := by
  intro x
  rw [dependence l X D u v W p i j hi hj]
  let b := intercept l X D u v W p i j
  have h : ((b.val % 2 : ℕ) : ZMod (q^2)) + 2 * ((b.val / 2 : ℕ) : ZMod (q^2)) = b := by
    rw [show (2 : ZMod (q^2)) = ((2:ℕ) : ZMod (q^2)) by norm_num, ← Nat.cast_mul, ← Nat.cast_add,
      Nat.mod_add_div, ZMod.natCast_zmod_val]
  unfold x tune
  rw [mul_assoc, mul_assoc, ZMod.inv_mul_of_unit _ hs, mul_one]
  exact sub_eq_of_eq_add h.symm

theorem tuned_cost (hi : i ≠ p) (hj : j ≠ p) (hs : IsUnit (slope l X p i j)) :
    (remainder l X (eliminate l X D u v W p (tune l X D u v W p i j)) u v W i j).natAbs ≤ 1 := by
  rw [residual_eq, reduced]
  split
  · rw [center, tuned_residue l X D u v W p i j hi hj hs]
    exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
  · decide

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Equation
