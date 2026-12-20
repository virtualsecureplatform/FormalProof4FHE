module
public import FormalProof4FHE.TFHE.PBSTentTranslate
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

theorem reflect (t : ℤ) :
    (∑ i : Word, fee (centered (t-i.val))) = 120478210162 := by
  refine Eq.trans ?_ ((Equiv.sum_comp (Equiv.neg Word)
    (fun i => fee (centered ((i.val:ℤ)+t)))).trans (translate t))
  refine Finset.sum_congr rfl fun i _ => congrArg fee (wrap _ _ ?_)
  simp only [Equiv.neg_apply,Fin.val_neg]
  by_cases hi : i = 0
  · subst i;norm_num [Int.ModEq]
  have h := i.isLt
  norm_num [Int.ModEq,hi] at h ⊢
  omega

end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
