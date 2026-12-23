module
public import FormalProof4FHE.TFHE.PBSMixedCountRoot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

variable (L R : List C) (z : Pos)

def dil (a : C) : Pos →+ Pos where
  toFun w := (a*w.1,a*w.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

theorem digit (a b : C) (i : Alphabet) :
    mark (a*b) i = dil a (mark b i) := by
  fin_cases i <;> simp [mark,dil]

theorem weighted (a : C) :
    paths (L.map (a*·) ++ R) z = ∑ w, paths L w * paths R (z - dil a w) := by
  induction L generalizing z with
  | nil =>
    rw [Finset.sum_eq_single 0]
    · simp [paths]
    · intro w _ hw
      simp [paths,hw]
    simp
  | cons b L ih =>
    simp only [List.map_cons,List.cons_append,paths,ih,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun w i => paths L (w-mark b i) * paths R (z-dil a w))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (mark b i)) _ _ fun w => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right,digit,map_add]
    rw [←sub_sub,sub_right_comm]

theorem scaled (a : C) (m n : ℕ) :
    paths (row m 1 ++ row n a) 0 =
      ∑ x, ∑ y, paths (row n 1) (x,y) * paths (row m 1) (-(a*x),-(a*y)) := by
  have he : row n a = (row n 1).map (a*·) := by simp [row]
  rw [exchange,he,weighted,Fintype.sum_prod_type]
  simp [dil]
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
