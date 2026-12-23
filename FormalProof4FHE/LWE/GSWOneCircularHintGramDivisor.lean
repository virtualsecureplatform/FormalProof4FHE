import FormalProof4FHE.LWE.GSWOneCircularHintGramBalance
import FormalProof4FHE.LWE.GSWOneCircularTensorDifference
import FormalProof4FHE.LWE.GSWOneCircularTensorLeading

/-! # A public quadratic approximation problem at a divisor of the stored modulus -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor
open Fraction Mixed.Normal Balance Carry Recycle

abbrev Masks (d n r : ℕ) := Matrix (Fin n) (Fin r) (ZMod d)
abbrev Coeff (r : ℕ) := Fraction.Index r → ℤ

variable {d q n r : ℕ} [NeZero d] [NeZero q]

def reduce (h : d ∣ q) (n r : ℕ) : Masks q n r →+ Masks d n r where
  toFun A := A.map (ZMod.castHom h (ZMod d))
  map_zero' := by ext; simp
  map_add' := by intros; ext; exact map_add (ZMod.castHom h (ZMod d)) _ _

omit [NeZero q] in
theorem onto (h : d ∣ q) (n r : ℕ) : Function.Surjective (reduce h n r) := by
  intro A
  refine ⟨A.map (fun x ↦ (x.val : ZMod q)),?_⟩
  ext i j
  simp [reduce]

def weightCost (H : Coeff r) (E : ℕ) := ∑ t, (H t).natAbs * (E*E)

def deviation (A : Masks d n r) (H : Coeff r) (u v : Fin n) (w : ℕ) (i j : Fin n) :=
  (∑ t, (H t : ZMod d) * (A i t.1 * A j t.2)) -
    (if i = u ∧ j = v then (w : ZMod d) else 0)

def mismatch (A : Masks d n r) (H : Coeff r) (u v : Fin n) (w : ℕ) (i j : Fin n) :=
  if i < j then LatticeCrypto.centeredRepr
    (deviation A H u v w i j + deviation A H u v w j i) else 0

def hit (A : Masks d n r) (H : Coeff r) (u v : Fin n) (w E T : ℕ) :=
  weightCost H E + (1+n) ≤ T ∧
    18 * n * (∑ i, ∑ j, mismatch A H u v w i j ^ 2) ≤
      ((4 * (T - (weightCost H E + (1+n))) : ℕ) : ℤ)^2

def inflate (n a : ℕ) (H : Coeff r) : Data n r :=
  ⟨fun t ↦ ⟨(a:ℤ) * H t,0⟩,0⟩

variable (A : Masks q n r) (H : Coeff r) (u v : Fin n) (w : ℕ) {a : ℕ}

def expression (i j : Fin n) :=
  (∑ t, H t * (lift (A i t.1) * lift (A j t.2))) -
    (if i = u ∧ j = v then (w:ℤ) else 0)

omit [NeZero q] in
theorem raw_eq (a : ℕ) (i j : Fin n) :
    raw (A,0) (inflate n a H) u v (a*w) i j =
      ((q:ℤ)*a) * expression A H u v w i j := by
  simp only [raw,inflate,tensor,coeff,expression,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,mul_zero,add_zero,mul_sub,Finset.mul_sum,Nat.cast_mul,mul_assoc]
  split <;> ring

omit [NeZero d] in
theorem projected (h : d ∣ q) (i j : Fin n) :
    (expression A H u v w i j : ZMod d) =
      deviation (reduce h n r A) H u v w i j := by
  have he (x : ZMod q) : (lift x : ZMod d) = ZMod.castHom h (ZMod d) x := by
    rw [← map_intCast (ZMod.castHom h (ZMod d)),cast_lift]
  simp only [expression,Int.cast_sub,Int.cast_sum,Int.cast_mul,he,deviation,
    reduce,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.map_apply]
  split <;> simp

omit [NeZero d] in
theorem scale_center (h : a*d = q) (x : ℤ) :
    (Mixed.Normal.center q (((q:ℤ)*a)*x)).natAbs ≤
      (((q:ℤ)*a) * LatticeCrypto.centeredRepr (x : ZMod d)).natAbs := by
  let z := LatticeCrypto.centeredRepr (x : ZMod d)
  have hd : (d:ℤ) ∣ x - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [z,← LatticeCrypto.centeredRepr_intCast]
  obtain ⟨t,ht⟩ := hd
  have he : ((((q:ℤ)*a)*x : ℤ) : ZMod (q^2)) = ((((q:ℤ)*a)*z : ℤ) : ZMod (q^2)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨t,?_⟩
    rw [← mul_sub,ht,Nat.cast_pow]
    have ha : (a:ℤ)*d = q := by exact_mod_cast h
    linear_combination ((q:ℤ)*t) * ha
  rw [Mixed.Normal.center,he]
  exact TFHE.NoiseBounds.centeredRepr_intCast_natAbs_le _

omit [NeZero d] in
theorem entry_le (h : d ∣ q) (ha : a*d = q) (i j : Fin n) :
    Balance.split (pairError (A,0) (inflate n a H) u v (a*w) i j) ≤
      ((q:ℤ)*a)^2 * mismatch (reduce h n r A) H u v w i j ^ 2 := by
  by_cases hij : i < j
  · rw [pairError,ite_eq_left hij,raw_eq,raw_eq,← mul_add,mismatch,ite_eq_left hij,
      ← projected,← projected,← Int.cast_add,← mul_pow]
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
      (least _ _ 0 (by rw [Int.natAbs_zero,add_zero]; exact scale_center ha _))
  simp [pairError,mismatch,hij,Balance.split]

omit [NeZero q] in
theorem cost_eq (a E : ℕ) :
    fixedCost (inflate n a H) q E = 4*q*(a * weightCost H E + (1+n)) := by
  simp only [fixedCost,inflate,charge,Pi.zero_apply,Int.natAbs_zero,zero_mul,
    Finset.sum_const_zero,add_zero,Int.natAbs_mul,Int.natAbs_natCast,weightCost,
    mul_add,Finset.mul_sum,mul_assoc]
  ring

omit [NeZero d] in
theorem lift_hit (h : d ∣ q) (ha : a*d = q) (E T : ℕ)
    (hp : hit (reduce h n r A) H u v w E T) :
    fits (A,0) (inflate n a H) u v (a*w) E (a*T) := by
  let b := T - (weightCost H E + (1+n))
  have hpos : 1 ≤ a := by
    have := NeZero.pos q
    by_contra! hz
    rw [show a = 0 by omega,zero_mul] at ha
    omega
  have ht : a * weightCost H E + (1+n) + a*b ≤ a*T := by
    have he : weightCost H E + (1+n) + b = T := Nat.add_sub_of_le hp.1
    have := congrArg (a * ·) he
    rw [mul_add,mul_add] at this
    have := Nat.le_mul_of_pos_left (1+n) hpos
    omega
  have hc : fixedCost (inflate n a H) q E + q*a*(4*b) ≤ 4*q*(a*T) := by
    rw [cost_eq]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (4*q) ht)
  refine ⟨by omega,?_⟩
  have hh : squared (A,0) (inflate n a H) u v (a*w) ≤
      ((q:ℤ)*a)^2 * (∑ i, ∑ j, mismatch (reduce h n r A) H u v w i j ^ 2) := by
    simp only [squared,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ entry_le A H u v w h ha i j
  have hb : q*a*(4*b) ≤ room (inflate n a H) q E (a*T) := by unfold room; omega
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℤ) ≤ 18*n)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hp.2 (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) 2

theorem uniform (h : d ∣ q) (P : Masks d n r → Prop) :
    Pr[fun A ↦ P (reduce h n r A) | $ᵗ Masks q n r] = Pr[P | $ᵗ Masks d n r] := by
  classical
  let f := reduce h n r
  let e := Tensor.Frame.Leading.split f (onto h n r)
  let S := Finset.univ.filter P
  have hc : (Finset.univ.filter fun A ↦ P (reduce h n r A)).card =
      S.card * Fintype.card f.ker := by
    rw [← Finset.card_univ,← Finset.card_product]
    apply Finset.card_bij' (fun x _ ↦ e x) (fun y _ ↦ e.symm y)
    · intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _⟩
    · intro y hy
      have he : reduce h n r (e.symm y) = y.1 := congrArg Prod.fst (e.apply_symm_apply y)
      rw [Finset.mem_filter,he]
      exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2⟩
    · exact fun _ _ ↦ e.symm_apply_apply _
    · exact fun _ _ ↦ e.apply_symm_apply _
  rw [probEvent_uniformSample,probEvent_uniformSample,hc,Fintype.card_congr e,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)

open LeftoverHash

def signs (x y : Fin r → Bool) (i : Fin r) := bit x i - bit y i

omit [NeZero d] in
theorem signed_sum (M : Recycle.Table (Vec d n) r) (x y : Fin r → Bool) (i : Fin n) :
    (∑ a, (signs x y a : ZMod d) * rows M i a) =
      (binarySubsetSum M x - binarySubsetSum M y) i := by
  simp only [signs,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,Pi.sub_apply,
    binarySubsetSum,Finset.sum_apply]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a _
  · cases hx : x a <;> simp [bit,hx]
    rfl
  · cases hy : y a <;> simp [bit,hy]
    rfl

omit [NeZero d] in
theorem exists_exact (M : Recycle.Table (Vec d n) r) (hc : Tensor.Difference.coversAll M)
    (E T : ℕ) (ht : r*r*(E*E) + (1+n) ≤ T) :
    ∃ H, weightCost H E + (1+n) ≤ T ∧ ∀ i j, deviation (rows M) H u v w i j = 0 := by
  obtain ⟨x,y,hx⟩ := hc (fun i ↦ if i = u then 1 else 0)
  obtain ⟨z,t,hz⟩ := hc (fun j ↦ if j = v then (w : ZMod d) else 0)
  let K : Coeff r := fun ab ↦ signs x y ab.1 * signs z t ab.2
  have hd (i j : Fin n) : deviation (rows M) K u v w i j = 0 := by
    have he : (∑ ab, (K ab : ZMod d) * (rows M i ab.1 * rows M j ab.2)) =
        (∑ a, (signs x y a : ZMod d) * rows M i a) *
          (∑ b, (signs z t b : ZMod d) * rows M j b) := by
      simp only [K,Fraction.Index,Fintype.sum_prod_type,Int.cast_mul,Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [deviation,he,signed_sum,signed_sum,hx,hz]
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]
  refine ⟨K, Nat.le_trans (Nat.add_le_add_right ?_ _) ht,hd⟩
  · refine le_trans (b := ∑ _ : Fraction.Index r, E*E) (Finset.sum_le_sum fun ab _ ↦ ?_)
      (by simp [Fraction.Index])
    have hl (f g : Fin r → Bool) (a : Fin r) : (signs f g a).natAbs ≤ 1 := by
      cases hf : f a <;> cases hg : g a <;> simp [signs,bit,hf,hg]
    unfold K
    rw [Int.natAbs_mul]
    simpa using Nat.mul_le_mul_right (E*E) (Nat.mul_le_mul (hl x y ab.1) (hl z t ab.2))

theorem exists_hit (M : Recycle.Table (Vec d n) r) (hc : Tensor.Difference.coversAll M)
    (E T : ℕ) (ht : r*r*(E*E) + (1+n) ≤ T) :
    ∃ H, hit (rows M) H u v w E T := by
  obtain ⟨K,hk,hd⟩ := exists_exact u v w M hc E T ht
  refine ⟨K,hk,?_⟩
  · have h0 : LatticeCrypto.centeredRepr (0 : ZMod d) = 0 :=
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (by
        simpa using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := d) 0))
    simp only [mismatch,hd,add_zero,h0,ite_self,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,mul_zero]
    exact sq_nonneg _

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor
