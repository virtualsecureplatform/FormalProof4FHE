module
public import FormalProof4FHE.TFHE.PBSNarrowUniform
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

def part (r h : ℤ) (d : Offset) (i : Suffix) :=
  r + 153442 - (d i).val - h

theorem range {r h : ℤ} (hr : -131072 ≤ r) (hu : r < 131072) (hh : |h| ≤ 98)
    (d : Offset) (i : Suffix) : 0 ≤ part r h d i ∧ part r h d i < 284612 := by
  rw [abs_le] at hh
  unfold part
  omega

theorem plus (x y : Space) (i : Suffix) :
    (((x+y) i).val:ℤ) ≡ (x i).val + (y i).val [ZMOD 2^32] := by
  simp only [Pi.add_apply,Fin.val_add,Int.natCast_emod,Int.natCast_add]
  exact Int.emod_emod _ _

theorem base (x y : Space) (d : Offset) (i : Suffix) :
    -(((x+(y+widen d)) i).val:ℤ) ≡ pair x y i - (d i).val [ZMOD 2^32] := by
  refine ((plus x _ i).trans ((plus_word y d i).add_left _)).neg.trans ?_
  unfold Rectangle.pair
  rw [neg_add,neg_add,←add_assoc]
  exact Int.ModEq.refl _

theorem incident (x y : Space) (d : Offset) (i : Suffix) (u : ℤ)
    (hu : pair x y i - expandedWord (pair x y i) 2 7 ≡ u [ZMOD 2^32]) :
    -(((x+(y+widen d)) i).val:ℤ) ≡
      expandedWord (pair x y i) 2 7 + part u 0 d i - 153442 [ZMOD 2^32] := by
  refine (base x y d i).trans ?_
  unfold part
  unfold Int.ModEq at hu ⊢
  omega

theorem other (x x' y : Space) (d : Offset) (i : Suffix) (u w h : ℤ)
    (hu : pair x' y i - expandedWord (pair x' y i) 2 7 ≡ u [ZMOD 2^32])
    (hw : w ≡ (x' i).val - ((x i).val:ℤ) + h [ZMOD 2^32]) :
    -(((x+(y+widen d)) i).val:ℤ) - w ≡
      expandedWord (pair x' y i) 2 7 + part u h d i - 153442 [ZMOD 2^32] := by
  refine ((base x y d i).sub hw).trans ?_
  unfold part
  unfold Rectangle.pair at hu ⊢
  unfold Int.ModEq at hu ⊢
  omega

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
