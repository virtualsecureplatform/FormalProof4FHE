import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMedianFamily
import FormalProof4FHE.LWE.GSWOneCircularTensorPass

/-! # Short public masks suffice for a fixed-pair certificate -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
open Recycle Carry Fraction LeftoverHash

variable {q n r : ℕ} [NeZero q] (A : Recycle.Table (Vec q n) r)
  (h b : ℕ) (x : Fin r → Bool) (u v : Fin n) (w : ℕ)

def high : Recycle.Table (Vec h n) r := fun a j ↦ ((A a j).val / b : ℕ)
def low (j : Fin n) := ∑ a, bit x a * ((A a j).val % b : ℕ)

def binary : Mixed.Normal.Data n r :=
  ⟨fun _ ↦ ⟨0,0⟩, fun i a ↦ if i = u then bit x a else 0⟩

omit [NeZero q] in
theorem low_le (hb : 0 < b) (j : Fin n) : (low A b x j).natAbs ≤ r*b := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin r, b) (Finset.sum_le_sum fun a _ ↦ ?_) (by simp)
  cases hx : x a
  · simp [bit,hx]
  simpa only [bit,hx,ite_true,one_mul,Int.natAbs_natCast] using (Nat.mod_lt (A a j).val hb).le

omit [NeZero q] in
theorem decomposition [NeZero h] (j : Fin n) :
    Tensor.linearLift A x j =
      (b:ℤ) * Tensor.linearLift (high A h b) x j + low A b x j +
      (b:ℤ)*h * (∑ a, bit x a * (((A a j).val / b / h : ℕ) : ℤ)) := by
  unfold Tensor.linearLift low
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (A a j).val b)
  have ht := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div ((A a j).val / b) h)
  simp only [Nat.cast_add, Nat.cast_mul] at he ht
  simp only [lift,high,ZMod.val_natCast]
  linear_combination -(bit x a) * he - (bit x a * b) * ht

theorem sufficient [NeZero h] (hb : 0 < b) (hq : q = b*h)
    (hit : binarySubsetSum (high A h b) x = fun j ↦ if j = v then (w : ZMod h) else 0)
    (E T : ℕ) (ht : r*E + n*(r*b) + 1 + n ≤ T) :
    Fits (Recycle.rows A,0) (binary x u) u v (b*w) E T := by
  let y := high A h b
  let z := fun j ↦ Tensor.linearLift y x j - if j = v then (w : ℤ) else 0
  have hd (j) : (h:ℤ) ∣ z j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [z,y,Int.cast_sub,Tensor.linear_cast,hit]
    split <;> simp
  let k := fun j ↦ z j / (h:ℤ) + ∑ a, bit x a * (((A a j).val / b / h : ℕ) : ℤ)
  have he (j) : Tensor.linearLift A x j =
      (if j = v then ((b*w:ℕ):ℤ) else 0) + low A b x j + (q:ℤ) * k j := by
    rw [decomposition A h b x, congrArg (Nat.cast : ℕ → ℤ) hq]
    unfold k
    rw [Nat.cast_mul, Nat.cast_mul, mul_add, mul_assoc (b:ℤ) (h:ℤ) (z j / (h:ℤ)),  Int.mul_ediv_cancel_of_dvd (hd j)]
    unfold z y
    split <;> ring
  let C : Mixed.Witness n r := ⟨⟨(binary x u).digits,0,0,
    fun i j ↦ if i = u then k j else 0⟩,(binary x u).B⟩
  have hr (i j) : Mixed.residual (Recycle.rows A,0) C u v (b*w) i j =
      if i = u then (q:ℤ) * low A b x j else 0 := by
    simp only [Mixed.residual, delta, C, binary, tensor, coeff, mul_zero, zero_add, zero_mul,
      Finset.sum_const_zero, Pi.zero_apply, sub_zero, ite_self]
    by_cases hi : i = u
    · simp only [hi, ite_true, true_and]
      change _ + (q:ℤ) * Tensor.linearLift A x j = _
      rw [he]
      split <;> ring
    simp [hi]
  refine accepts_mixed _ _ _ _ _ _ _ C rfl ?_
  have hc : Mixed.cost C E ≤ r*E := by
    unfold Mixed.cost
    rw [Finset.sum_comm]
    simp [C,binary,apply_ite Int.natAbs,ite_mul]
    refine le_trans (b := ∑ _ : Fin r, E) (Finset.sum_le_sum fun a _ ↦ ?_) (by simp)
    cases hx : x a <;> simp [bit,hx]
  have hl : (∑ j, (low A b x j).natAbs) ≤ n*(r*b) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ low_le A b x hb j
  have hg : (∑ t, charge n E (C.quad.digits t)) = 0 := by simp [C,binary,charge]
  unfold Mixed.Valid
  rw [hg,zero_add]
  simp only [hr, apply_ite Int.natAbs, Int.natAbs_zero, Int.natAbs_mul, Int.natAbs_natCast]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  nlinarith [Nat.mul_le_mul_left q (show Mixed.cost C E + (∑ j, (low A b x j).natAbs) + 1 + n ≤ T by omega)]

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
