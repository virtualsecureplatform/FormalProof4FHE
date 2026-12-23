import FormalProof4FHE.LWE.GSWOneCircularHint

/-! # One shared scalar for the affine corrections of the full GSW key -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open TFHE.NoiseBounds LatticeCrypto

def step (T L : ℕ) := T / (2 * (L+1)) + 1

theorem cover {q T L N : ℕ} (hq : q ≤ N*T) (z : ℕ) (hz : z < q) :
    ∃ b : Fin (2*(L+1)*N+1), b.val * step T L ≤ z ∧
      2 * ((z - b.val * step T L) * L) ≤ T := by
  let d := step T L
  have hd : 0 < d := Nat.succ_pos _
  have h : T < 2*(L+1)*d := by
    unfold d step
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have hi : z / d < 2*(L+1)*N := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_right_comm, Nat.mul_comm _ N]
    exact (hz.trans_le hq).trans_le (Nat.mul_le_mul_left N h.le)
  refine ⟨⟨z / d, hi.trans (Nat.lt_succ_self _)⟩, Nat.div_mul_le_self _ _, ?_⟩
  change 2 * ((z - z / d * d) * L) ≤ T
  rw [← Nat.mod_eq_sub_div_mul, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm 2 L]
  have hm : z % d ≤ T / (2*(L+1)) := Nat.le_of_lt_succ (Nat.mod_lt z hd)
  rw [Nat.mul_comm L 2, Nat.mul_comm]
  exact (Nat.mul_le_mul hm (Nat.mul_le_mul_left 2 (Nat.le_succ L))).trans
    (Nat.div_mul_le_self _ _)

variable {q n r : ℕ} [NeZero q]

def along (H G : Builder q n r) (z : ℕ) : Builder q n r := fun X i j ↦
  H X i j + (z : ZMod q) • G X i j

omit [NeZero q] in
theorem along_value (H G : Builder q n r) (z : ℕ) (s : Fin n → ZMod q)
    (X : BatchTranscript (ZMod q) n r) (i j : Fin n) :
    value s (along H G z X i j) =
      value s (H X i j) + (z : ZMod q) * value s (G X i j) := by
  simp [along, value, dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_left_comm, add_assoc, add_left_comm]

theorem move {z y L T : ℕ} (a g : ZMod q) (hy : y ≤ z)
    (hs : 2*((z-y)*L) ≤ T) (hg : (centeredRepr g).natAbs ≤ L)
    (ha : 2*(centeredRepr (a + (z : ZMod q)*g)).natAbs ≤ T) :
    (centeredRepr (a + (y : ZMod q)*g)).natAbs ≤ T := by
  have h := (centeredRepr_mul_natAbs_le ((z-y:ℕ) : ZMod q) g).trans
    (Nat.mul_le_mul (centeredRepr_natCast_natAbs_le (q := q) (z-y)) hg)
  have hb := centeredRepr_sub_natAbs_le (a + (z : ZMod q)*g) (((z-y:ℕ) : ZMod q)*g)
  rw [Nat.cast_sub hy, show a + (z : ZMod q)*g - ((z : ZMod q)-y)*g = a + (y : ZMod q)*g by ring] at hb
  rw [Nat.cast_sub hy] at h
  omega

def helper (f : Fin n → Fin n → Fin r) : Builder q n r := fun X i j ↦
  (fun a ↦ -X.1 a (f i j), X.2 (f i j))

omit [NeZero q] in
theorem helper_value (f : Fin n → Fin n → Fin r) (s : Fin n → ZMod q)
    (X : BatchTranscript (ZMod q) n r) (i j : Fin n) :
    value s (helper f X i j) = X.2 (f i j) - Matrix.vecMul s X.1 (f i j) := by
  simp [value, helper, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line
