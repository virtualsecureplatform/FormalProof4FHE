import FormalProof4FHE.LWE.GSWOneCircularHintProjectFamily
import FormalProof4FHE.LWE.GSWOneCircularMixedNormal

/-! # Constructing all exact-equation multipliers from three coordinates -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
open Mixed.Normal

variable {n q : ℕ} [NeZero q] (R : Fraction.Tensor n) (v : Fin n → ℤ)

structure Triangle (n : ℕ) where
  p : Fin n
  a : Fin n
  b : Fin n
  pa : p ≠ a
  pb : p ≠ b
  ab : a ≠ b

variable (t : Triangle n)

def anchors := v t.p = 1 ∧ v t.a = 1 ∧ v t.b = 1

def edge (i j : Fin n) := R i j + R j i

def estimate := edge R t.a t.b - edge R t.p t.a - edge R t.p t.b

def solve (i : Fin n) :=
  if i = t.p then estimate R t / 2
  else -edge R t.p i - estimate R t / 2 * v i

def discrepancy (c : Fin n → ℤ) (i j : Fin n) :=
  edge R i j + c i * v j + c j * v i

/-- Existence of a good modular fit. The solver receives no witnesses. -/
def Fits (q B : ℕ) :=
  ∃ c : Fin n → ℤ, ∀ i j, i ≠ j → ∃ z : ℤ,
    (discrepancy R v c i j - (q:ℤ)^2 * z).natAbs ≤ B

variable (q) in
theorem star (h : anchors v t) (j : Fin n) (hj : t.p ≠ j) :
    center q (discrepancy R v (solve R v t) t.p j) = 0 := by
  have hz : discrepancy R v (solve R v t) t.p j = 0 := by
    simp only [discrepancy, solve, ite_true, ite_eq_right hj.symm, h.1]
    ring
  rw [hz, center]
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
    (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le 0))

def loss (V B : ℕ) := B + B*V + B*V + (3*B+1)*V*V

variable (q) in
theorem fit_bound {V B : ℕ} (h : anchors v t) (hv : ∀ i, (v i).natAbs ≤ V)
    (hf : Fits R v q B) (i j : Fin n) (hij : i ≠ j) :
    (center q (discrepancy R v (solve R v t) i j)).natAbs ≤ loss V B := by
  by_cases hi : i = t.p
  · subst i
    rw [star q R v t h j hij, Int.natAbs_zero]
    exact Nat.zero_le _
  by_cases hj : j = t.p
  · subst j
    rw [show discrepancy R v (solve R v t) i t.p = discrepancy R v (solve R v t) t.p i by
      unfold discrepancy edge; ring, star q R v t h i hij.symm, Int.natAbs_zero]
    exact Nat.zero_le _
  obtain ⟨c,hc⟩ := hf
  obtain ⟨zij,hij'⟩ := hc i j hij
  obtain ⟨zi,hi'⟩ := hc t.p i (Ne.symm hi)
  obtain ⟨zj,hj'⟩ := hc t.p j (Ne.symm hj)
  obtain ⟨za,ha⟩ := hc t.p t.a t.pa
  obtain ⟨zb,hb⟩ := hc t.p t.b t.pb
  obtain ⟨zab,hab⟩ := hc t.a t.b t.ab
  let e := fun a b z ↦ discrepancy R v c a b - (q:ℤ)^2 * z
  let d := e t.a t.b zab - e t.p t.a za - e t.p t.b zb - estimate R t % 2
  have hd : d.natAbs ≤ 3*B+1 := by
    have hr : (estimate R t % 2).natAbs ≤ 1 := by omega
    refine (Int.natAbs_sub_le _ _).trans (le_trans (Nat.add_le_add
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
        ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add hab ha)) hb)) hr) ?_)
    omega
  let y := e i j zij - e t.p i zi * v j - e t.p j zj * v i - d * v i * v j
  have hy : discrepancy R v (solve R v t) i j - y =
      (q:ℤ)^2 * (zij - zi*v j - zj*v i - (zab-za-zb)*v i*v j) := by
    simp only [y, d, e, discrepancy, solve, ite_eq_right hi, ite_eq_right hj,
      h.1, h.2.1, h.2.2]
    rw [Int.emod_def]
    unfold estimate
    ring
  have hz : (discrepancy R v (solve R v t) i j : ZMod (q^2)) = (y : ZMod (q^2)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hy, Nat.cast_pow]
    exact dvd_mul_right _ _
  rw [center, hz]
  refine (TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _).trans ?_
  have hm {x : ℤ} {N : ℕ} (hx : x.natAbs ≤ N) (a : Fin n) :
      (x * v a).natAbs ≤ N*V := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx (hv a)
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add hij' (hm hi' j))) (hm hj' i)))
    (hm (hm hd i) j))

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Project
