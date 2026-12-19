module
public import FormalProof4FHE.TFHE.PBSSmoothWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
abbrev Space := Suffix → Word
abbrev Offset := Suffix → Fin 22272

def suffix (x : Cipher) : Space := fun i => (x (some (rear (rearAt i)))).toFin
def widen (d : Offset) : Space := fun i => ⟨(d i).val,by omega⟩

theorem injective : Function.Injective widen := by
  intro x y h
  funext i
  have he := congrArg Fin.val (congrFun h i)
  exact Fin.ext he


end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
