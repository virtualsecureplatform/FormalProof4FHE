module
public import FormalProof4FHE.TFHE.PBSTentPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (Delta height)

theorem translate (t : ℤ) :
    (∑ i : Word, fee (centered (i.val+t))) = 120478210162 := by
  let e := Equiv.addRight (((t+2147483648:ℤ):Word))
  refine Eq.trans ?_ ((Equiv.sum_comp e
    (fun i => fee (centered ((i.val:ℤ)-2147483648)))).trans area)
  refine Finset.sum_congr rfl fun i _ => congrArg fee (wrap _ _ ?_)
  simp only [e,Equiv.coe_addRight,Fin.val_add,Fin.val_intCast]
  norm_num [Int.ModEq]
  omega

end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
