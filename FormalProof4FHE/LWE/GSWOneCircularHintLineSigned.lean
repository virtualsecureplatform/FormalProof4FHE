import FormalProof4FHE.LWE.GSWOneCircularTensorDifference
import FormalProof4FHE.LWE.GSWOneCircularHintLineCompile

/-! # Simultaneous linear witnesses independent of the shared first mask -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Signed
open Recycle Tensor Tensor.Difference Carry Mixed.Normal Retry
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters LeftoverHash

variable {k r : ℕ} (A : Recycle.Table (VecAt k) r) (c : VecAt k)
  (u v : Fin (dimension k)) (W E : ℕ) (x y : Fin r → Bool)

def data : Data (dimension k) (r+1) :=
  ⟨fun _ ↦ ⟨0,0⟩,fun i ↦ Fin.cons 0 fun j ↦ if i = u then bit x j - bit y j else 0⟩

theorem linear (i j : Fin (dimension k)) :
    (∑ t, (data u x y).B i t * lift ((prepend c (rows A)) j t)) =
      if i = u then linearLift A x j - linearLift A y j else 0 := by
  rw [Fin.sum_univ_succ]
  by_cases h : i = u <;>
    simp [data,prepend,h,linearLift,sub_mul,Finset.sum_sub_distrib]
  rfl

theorem zero_raw
    (h : binarySubsetSum A x - binarySubsetSum A y =
      fun j ↦ if j = v then (W : ZMod (modulus k)) else 0) (i j : Fin (dimension k)) :
    (raw (prepend c (rows A),0) (data u x y) u v W i j : ZMod ((modulus k)^2)) = 0 := by
  have ht : Fraction.tensor (prepend c (rows A),0) (data u x y).digits i j = 0 := by
    simp [Fraction.tensor,data,Fraction.coeff]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, raw, ht]
  dsimp only
  rw [linear]
  by_cases hi : i = u
  · have hd : (modulus k : ℤ) ∣ linearLift A x j - linearLift A y j -
        (if j = v then (W:ℤ) else 0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub,
        linear_cast, linear_cast]
      have hj := congrFun h j
      simp only [Pi.sub_apply] at hj
      rw [hj]
      split <;> simp
    rw [Nat.cast_pow,sq]
    convert mul_dvd_mul_left (modulus k : ℤ) hd using 1
    by_cases hj : j = v <;> simp [hi,hj]
    ring
  · simp [hi]

theorem cheap_data
    (h : binarySubsetSum A x - binarySubsetSum A y =
      fun j ↦ if j = v then (W : ZMod (modulus k)) else 0) :
    score (prepend c (rows A),0) (data u x y) u v W E ≤
      modulus k * (r * E + 1 + dimension k) := by
  have hz (i j : Fin (dimension k)) :
      pairError (prepend c (rows A),0) (data u x y) u v W i j = 0 := by
    have h0 : LatticeCrypto.centeredRepr (0 : ZMod ((modulus k)^2)) = 0 :=
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (by
        simpa using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := (modulus k)^2) 0))
    simp only [pairError,center,Int.cast_add,zero_raw A c u v W x y h,add_zero,h0,ite_self]
  have hb : (∑ i, ∑ j, ((data u x y).B i j).natAbs * E) ≤ r * E := by
    rw [Finset.sum_eq_single u]
    · rw [Fin.sum_univ_succ]
      simp only [data,Fin.cons_zero,Fin.cons_succ,ite_true,Int.natAbs_zero,zero_mul,zero_add]
      refine le_trans (b := ∑ _ : Fin r, E) (Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
      cases hx : x j <;> cases hy : y j <;> simp [bit,hx,hy]
    · intro i _ hi
      rw [Fin.sum_univ_succ]
      simp [data,hi]
    · simp
  have hd : (∑ t, Fraction.charge (dimension k) E ((data u x y).digits t)) = 0 := by
    simp [data,Fraction.charge]
  simp only [score,hz,hd,Int.natAbs_zero,Finset.sum_const_zero,zero_add,add_zero]
  nlinarith [Nat.mul_le_mul_left (modulus k) hb]

theorem feasible (ha : coversAll A) (a : Fin (dimension k) → ℤ) (K : ℕ) :
    ∃ D : Data (dimension k) (r+1),
      Project.objective (prepend c (rows A),0) D u v W a K E ≤
        modulus k * (r * E + 1 + dimension k) := by
  obtain ⟨x,y,h⟩ := ha (fun j ↦ if j = v then (W : ZMod (modulus k)) else 0)
  exact ⟨data u x y, (objective_le _ _ _ _ _ _ _ _).trans (cheap_data A c u v W E x y h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Signed
