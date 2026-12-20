module
public import FormalProof4FHE.TFHE.PBSStairFields
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
variable (s : Setup stock) (b : Bool) (e : Word)
variable (a : Suffix → Sign) (d : Direction)

def address (a : Suffix → Sign) : RightMask := (0,word ∘ a)

def request : Cipher :=
  let x := encrypt s (rightMask (address a)) b e
  Native.combine .nand x x

theorem response_digit (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r (request s b e a) = if r.val = 0 then -value (a i) else 0 := by
  simp only [Direct.digit,request,Native.combine,encrypt_rear]
  exact digit _ _

def cell (d : Direction) (i : Suffix) := d i ⟨0,by decide⟩ ⟨0,by decide⟩


def field (i : Suffix) (r : Fin stock.ksRows) (z : ℤ) :=
  (digitSign z : Z) * (if h : slot z < halfStep stock.ksBits then d i r ⟨slot z,h⟩ else 0)

abbrev bottom : Fin stock.ksRows := ⟨0,by decide⟩

theorem zero_field (i : Suffix) (r : Fin stock.ksRows) : field d i r 0 = 0 := by
  rw [field,show digitSign 0 = 0 by rfl,Int.cast_zero,zero_mul]

theorem signed (i : Suffix) (x : Sign) :
    -field d i bottom (-value x) = (value x : Z) * cell d i := by
  rcases x with (_|(_|_)) <;>
    norm_num [field,value,digitSign,slot,show halfStep stock.ksBits = 2 by decide,cell]

theorem response_one (i : Suffix) :
    -(∑ r, field d i r (Direct.digit i r (request s b e a))) =
      (value (a i) : Z) * cell d i := by
  rw [Finset.sum_eq_single_of_mem bottom (Finset.mem_univ _)]
  · rw [response_digit,ite_eq_left (show bottom.val = 0 from rfl),signed]
  intro r _ hr
  have hh : r.val ≠ 0 := fun h => hr (Fin.ext h)
  rw [response_digit,ite_eq_right hh,zero_field]

theorem part (c : Cipher) (i : Suffix) (r : Fin stock.ksRows) :
    (∑ b : Bool, coeff c (singleRow i r (Rectangle.slotAt b) 1) * d i r (Rectangle.slotAt b)) =
      -field d i r (Direct.digit i r c) := (Leaf.piece c d i r).symm

theorem per_suffix (c : Cipher) (i : Suffix) :
    (∑ r, ∑ b : Bool, coeff c (singleRow i r (Rectangle.slotAt b) 1) * d i r (Rectangle.slotAt b)) =
      -(∑ r, field d i r (Direct.digit i r c)) := by
  rw [←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => part d c i r

theorem response :
    coeff (request s b e a) d = ∑ i, (value (a i) : Z) * cell d i := by
  rw [Leaf.slots]
  exact Finset.sum_congr rfl fun i _ =>
    (per_suffix d (request s b e a) i).trans (response_one s b e a d i)
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
