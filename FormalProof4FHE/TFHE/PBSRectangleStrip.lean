module
public import FormalProof4FHE.TFHE.PBSRectanglePack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
abbrev Marks := Suffix → Tag
def pair (x y : Space) (i : Suffix) : ℤ := -((x i).val:ℤ) - (y i).val
def label (x y : Space) : Marks := fun i => tag (pair x y i)

theorem label_comm (x y : Space) : label x y = label y x := by
  funext i
  unfold label pair
  rw [show -((x i).val:ℤ) - (y i).val = -((y i).val:ℤ) - (x i).val by ring]

def rect (x x' y y' : Space) :=
  label x y - label x' y - label x y' + label x' y' = 0

def strip (f : Suffix → ℤ) (x y : Space) :=
  ∀ i, band 306688 (175616 - f i - (x i).val - (y i).val)

theorem in_strip (f : Suffix → ℤ) (x y : Space) (d e : Offset)
    (h : ∀ i, f i = expandedWord (pair x y i) 2 7) :
    strip f (x+widen d) (y+widen e) := by
  intro i
  obtain ⟨u,hl,hh,he⟩ := Smooth.residual (pair x y i)
  rw [←h] at he
  refine ⟨u+175616-(d i).val-(e i).val,by omega,by omega,?_⟩
  refine ((plus_word x d i |>.sub_left _).sub (plus_word y e i)).trans ?_
  refine Int.ModEq.trans ?_ (((he.add_right 175616).sub_right _).sub_right _)
  apply congrArg (fun z : ℤ => z % 2^32)
  unfold pair
  ring
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
