module
public import FormalProof4FHE.TFHE.PBSPaddedTen
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Rectangle (slotAt)
open Chronology (read)

theorem index_injective : Function.Injective (fun i : Suffix => some (rear (rearAt i))) := by
  intro i j h
  have he : rearAt i = rearAt j := by
    have hv : 630 + (rearAt i).val = 630 + (rearAt j).val :=
      congrArg Fin.val (Option.some.inj h)
    exact Fin.ext (Nat.add_left_cancel hv)
  simpa only [Chronology.invol] using congrArg rearAt he

def encode (x : Space) : Cipher :=
  Function.extend (fun i : Suffix => some (rear (rearAt i))) (fun i => BitVec.ofFin (x i)) 0

theorem recover (x : Space) : Smooth.suffix (encode x) = x := by
  funext i
  rw [Smooth.suffix,encode,index_injective.extend_apply]

theorem component (z : ℤ) (u : Fin (halfStep stock.ksBits) → Z) (hz : -2 ≤ z ∧ z < 2) :
    -(digitSign z : Z) * (if h : slot z < halfStep stock.ksBits then u ⟨slot z,h⟩ else 0) =
      ∑ b : Bool, (-(digitSign z : Z) * (if slot z = (slotAt b).val then (1:Z) else 0)) * u (slotAt b) := by
  rw [Fintype.sum_bool]
  obtain ⟨hl,hh⟩ := hz
  interval_cases z <;> norm_num [slotAt,digitSign,slot,show halfStep stock.ksBits = 2 by decide]

theorem piece (c : Cipher) (d : Direction) (i : Suffix) (r : Fin stock.ksRows) :
    -(let z := Direct.digit i r c
      (digitSign z : Z) * (if h : slot z < halfStep stock.ksBits then d i r ⟨slot z,h⟩ else 0)) =
      ∑ b : Bool, coeff c (singleRow i r (slotAt b) 1) * d i r (slotAt b) := by
  simp only [single_eq,←neg_mul]
  exact component (Direct.digit i r c) (d i r) (Five.digit_range _ _ _)

theorem expand_neg {ι κ : Type} [Fintype ι] [Fintype κ] (A B : ι → κ → Z)
    (h : ∀ i j, -A i j = B i j) :
    -(∑ i, ∑ j, A i j) = ∑ i, ∑ j, B i j := by
  simp only [←h,Finset.sum_neg_distrib]

theorem slots (c : Cipher) (d : Direction) :
    coeff c d = ∑ i, ∑ r, ∑ b : Bool,
      coeff c (singleRow i r (slotAt b) 1) * d i r (slotAt b) := by
  exact expand_neg (fun i : Suffix => fun r : Fin stock.ksRows =>
      let z := ksDigit stock (c (some (rear i))).toNat r
      (digitSign z : Z) * (if h : slot z < halfStep stock.ksBits then d i r ⟨slot z,h⟩ else 0))
    (fun i r => ∑ b : Bool, coeff c (singleRow i r (slotAt b) 1) * d i r (slotAt b))
    (piece c d)

theorem linear_form (c : Cipher) (d : Direction) :
    bitRow c d = ∑ i, ∑ r, ∑ b : Bool,
      bitRow c (singleRow i r (slotAt b) 1) * red (d i r (slotAt b)) := by
  rw [bitRow,slots]
  simp only [map_sum,map_mul,bitRow]

theorem point {A B C : Type} (s : Finset Op) (f : Op → A → B → C → ZMod 2)
    (h : ∑ p ∈ s, f p = 0) (x : A) (y : B) (z : C) :
    ∑ p ∈ s, f p x y z = 0 := by
  have he := congrFun (congrFun (congrFun h x) y) z
  simpa only [Finset.sum_apply,Pi.zero_apply] using he

theorem sum_zero (f : ℕ → Cipher) (s : Finset Op)
    (h : edgesum s (fun j => Smooth.suffix (f j)) = 0) (d : Direction) :
    ∑ p ∈ s, bitRow (read f p) d = 0 := by
  simp only [linear_form _ d]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  rw [← Finset.sum_mul]
  have hh := point s (fun p => label (Smooth.suffix (f p.1)) (Smooth.suffix (f p.2))) h
    (rearAt i) r b
  have ht : (∑ p ∈ s, bitRow (Chronology.read f p) (singleRow i r (slotAt b) 1)) = 0 := by
    refine Eq.trans ?_ hh
    refine Finset.sum_congr rfl fun p _ => ?_
    have hy := Chronology.active f p (rearAt i) r b
    rw [Chronology.invol] at hy
    exact hy
  rw [ht,zero_mul]
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
