import FormalProof4FHE.LWE.GSWOneCircularTensor

/-! # Exact high digits from two subset sums of the same mask matrix -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor
open Recycle Carry Fraction LeftoverHash

variable {q n r : ℕ} [NeZero q] (A : Recycle.Table (Vec q n) r)

def linearLift (x : Fin r → Bool) (i : Fin n) :=
  ∑ a, bit x a * lift (A a i)

theorem linear_cast (x : Fin r → Bool) (i : Fin n) :
    (linearLift A x i : ZMod q) = binarySubsetSum A x i := by
  simp only [linearLift, Int.cast_sum, Int.cast_mul, cast_lift, binarySubsetSum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  cases h : x a <;> simp [bit, h]

def outer (x y : Fin r → Bool) : Fraction.Table r :=
  fun t ↦ ⟨bit x t.1 * bit y t.2, 0⟩

omit [NeZero q] in
theorem outer_tensor (x y : Fin r → Bool) (i j : Fin n) :
    tensor (rows A,0) (outer x y) i j = (q:ℤ) * (linearLift A x i * linearLift A y j) := by
  simp only [tensor, outer, coeff, add_zero, show ∀ a i, rows A i a = A a i from fun _ _ ↦ rfl, linearLift,
    Index, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem exists_pass (ha : Function.Surjective (binarySubsetSum A))
    (u v : Fin n) (W E T : ℕ) (ht : r*r*(E*E) + 1 + n ≤ T) :
    ∃ C : Certificate n r, Pass (rows A,0) C u v W E T := by
  obtain ⟨x,hx⟩ := ha (fun i ↦ if i = u then 1 else 0)
  obtain ⟨y,hy⟩ := ha (fun j ↦ if j = v then (W : ZMod q) else 0)
  let d : Fraction.Tensor n := fun i j ↦
    linearLift A x i * linearLift A y j - (if i = u ∧ j = v then (W:ℤ) else 0)
  have hd (i j : Fin n) : (q:ℤ) ∣ d i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold d
    rw [Int.cast_sub, Int.cast_mul, linear_cast, linear_cast, hx, hy]
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]
  let C : Certificate n r := ⟨outer x y, 0, 0, fun i j ↦ d i j / (q:ℤ)⟩
  have he (i j : Fin n) : delta (rows A,0) C u v W i j = 0 := by
    simp only [delta, C, outer_tensor, Pi.zero_apply, ite_self, sub_zero]
    rw [sq, mul_assoc (q:ℤ) (q:ℤ), Int.mul_ediv_cancel_of_dvd (hd i j)]
    unfold d
    split <;> ring
  have hb : (∑ t, charge n E (C.digits t)) ≤ r*r*(E*E) := by
    refine le_trans (b := ∑ _ : Index r, E*E) (Finset.sum_le_sum fun t _ ↦ ?_)
      (by simp [Index])
    cases h : x t.1 <;> cases g : y t.2 <;> simp [C, outer, charge, bit, h, g]
  refine ⟨C, ?_⟩
  simp only [Pass, he, Int.natAbs_zero, Finset.sum_const_zero, add_zero]
  nlinarith [Nat.mul_le_mul_left q (show (∑ t, charge n E (C.digits t)) + 1 + n ≤ T by omega)]

end FormalProof4FHE.LWE.GSWOneCircular.Tensor
