import FormalProof4FHE.LWE.GSWOneCircularRoundOrdinarySecurity

/-! # One product in the upper half of a rounded equation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundCarry
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)




open RoundTriangle (Report truncate report)
open Sketch (accept)

open RoundTriangle (maskWidth tail)
open HelperEntropy (join high)
open VectorOnly (useRange)
open NativeTriangle (place)

/-! ## Splitting the response by ordinary integer division -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "P" => ZMod p
local notation "V" => ZMod v
local notation "Y" => ZMod y
local notation "C" => Fin (Nat.choose d 2)
local notation "I" => Fin d
local notation "LB" => Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod m)
local notation "Ks" => Bits d
local notation "fullBits" s:arg => binaryEmbed (R := ZMod p) s

def total (s : Ks) (X : LB) (c : C) := ∑ i, if s i then (X i c).val else 0

def carry (v : ℕ) (s : Ks) (X : LB) (c : C) : ZMod v := ↑(total s X c / m)

def first (z v : ℕ) (s : Ks) (X : LB) (c : C) : ZMod v := ↑(total s X c / z)

theorem carry_bound (s : Ks) (X : LB) (c : C) :
    total s X c / m ≤ d := by
  have h : total s X c ≤ d*m := by
    refine le_trans (b := ∑ _ : I, m) (Finset.sum_le_sum ?_) (by simp)
    intro i _
    split
    · exact (X i c).val_lt.le
    exact Nat.zero_le _
  exact Nat.div_le_of_le_mul (h.trans_eq (Nat.mul_comm _ _))

omit [NeZero p] [NeZero m] in
theorem total_eq (s : Ks) (X : LB) (c : C) :
    ((fullBits s) ᵥ* HelperEntropy.low p X) c = (total s X c : P) := by
  simp only [vecMul,dotProduct,HelperEntropy.low,of_apply,binaryEmbed,total,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp

omit [NeZero p] [NeZero m] [NeZero y] in
theorem rounded_word (hp : p = m*v) (hm : m = z*v) (hy : y = v*v)
    (x : ℕ) (a : V) :
    truncate z y ((x:P) + high hp a) = (((x% m)/z:ℕ) : Y) +
      high hy (((x/m:ℕ):V) + a) := by
  have h : p = z*y := by rw [hp,hm,hy,mul_assoc]
  have f : x + m*a.val = x%m + z*(v*(x/m+a.val)) := by
    calc
      _ = x%m + m*(x/m) + m*a.val := by rw [Nat.mod_add_div]
      _ = _ := by rw [hm]; ring
  rw [map_add,NativeTriangle.high_nat hy]
  change (↑((((x:P) + ((m*a.val:ℕ) : P)).val / z)) : Y) = _
  rw [← Nat.cast_add,ZMod.val_natCast,h,Nat.mod_mul_right_div_self,
    ZMod.natCast_mod,f,Nat.add_mul_div_left _ _ (NeZero.pos _),Nat.cast_add]
  change _ = _ + (_ + ((v*a.val : ℕ) : Y))
  rw [Nat.mul_add,Nat.cast_add]

omit [NeZero m] [NeZero v] [NeZero z] in
theorem first_val (hm : m = z*v) (s : Ks) (X : LB) (c : C) :
    (first z v s X c).val = (total s X c % m) / z := by
  rw [first,ZMod.val_natCast]
  have hx (x : ℕ) : x / z % v = x % m / z := by rw [hm,Nat.mod_mul_right_div_self]
  exact hx _

end

/-! ## The term in the second response is one product with unit coefficient -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "V" => ZMod v
local notation "Y" => ZMod y
local notation "C" => Fin (Nat.choose d 2)
local notation "I" => Fin d
local notation "L" => Recycle.Table (Recycle.Vec m d) (Nat.choose d 2)
local notation "H" => Recycle.Table (Recycle.Vec v d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod v
local notation "Pair" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Ks" => Bits d
local notation "bits" s:arg => binaryEmbed (R := ZMod v) s

def view (z : ℕ) (s : Ks) (X : L) (D : H) (flag : Bool) : Pair :=
  ((rows X,first z v s (rows X)),encode (bits s) D
    (carry v s (rows X) + if flag then Triangle.signal 0 s else 0))

def pack (p y : ℕ) (T : Pair) : Report p y d :=
  (join p T.1.1 T.2.1,fun c ↦ ((T.1.2 c).val : ZMod y) + ((v*(T.2.2 c).val : ℕ) : ZMod y))

omit [NeZero m] [NeZero v] in
theorem change (z : ℕ) (s : Ks) (X : L) (D : H) (i j : I) (h : i < j) :
    (view z s X D true).2.2 (Triangle.rank i j h) =
      (view z s X D false).2.2 (Triangle.rank i j h) -
        binaryEmbed (R := V) s i * binaryEmbed s j := by
  simp only [view,encode,Recycle.batch,Bool.false_eq_true,ite_false,ite_true,add_zero,
    Pi.add_apply,Triangle.signal_rank,pow_zero,one_mul,sub_eq_add_neg,add_assoc]

omit [NeZero p] [NeZero y] in
theorem packed (hp : p = m*v) (hm : m = z*v) (hy : y = v*v) {r : ℕ} (hr : v = 2^r)
    (s : Ks) (X : L) (D : H) (flag : Bool) :
    report z y r s (place p X D) flag = pack p y (view z s X D flag) := by
  have ht : high hy ∘ Triangle.signal (q := v) 0 s = Triangle.signal (q := y) r s :=
    NativeTriangle.high_signal hy s (by rw [pow_zero,mul_one,hr])
  refine Prod.ext ?_ ?_
  · simp [report,pack,view,encode,Recycle.batch,place]
  funext c
  have h := congrFun ht c
  simp only [Function.comp_apply] at h
  simp only [report,pack,view,place,encode,Recycle.batch,Equiv.apply_symm_apply,
    HelperEntropy.body_join hp,Pi.add_apply,Function.comp_apply,total_eq]
  rw [rounded_word hp hm hy,← first_val hm s (rows X) c]
  change ((first z v s (rows X) c).val : Y) + high hy
    (carry v s (rows X) c + ((bits s) ᵥ* rows D) c) +
    ((if flag then Triangle.signal r s else 0 : C → Y) c) =
      ((first z v s (rows X) c).val : Y) + high hy
        (((bits s) ᵥ* rows D) c + (carry v s (rows X) c +
          (if flag then Triangle.signal 0 s else 0 : Body) c))
  cases flag <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Pi.zero_apply,add_zero,map_add,h] <;> abel

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundCarry
