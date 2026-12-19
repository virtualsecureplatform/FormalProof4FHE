module
public import FormalProof4FHE.TFHE.PBSResponseMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
variable (s : Setup stock) (x : Errors stock) (c : Cipher)
def lowPhase (W : SwitchMasks) : Z :=
  (addressWords (addr s x c W) none : Z) - changeAt s (mask s x c W) none

theorem translation (W : SwitchMasks) (d : Direction) (u : Vector) :
    lowPhase s x c (W + move d u) = lowPhase s x c W := by
  have hm (i : RoundIdx) : mask s x c (W + move d u) i =
      mask s x c W i + coeff c d * u i := delta s x c W d u (some i)
  rw [lowPhase,lowPhase,delta]
  simp only [changeAt,hm,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    mul_left_comm (coeff c d)]
  abel

theorem complete {W V : SwitchMasks} (h : mask s x c W = mask s x c V) :
    addr s x c W = addr s x c V := by
  have hm : (addr s x c W).mask = (addr s x c V).mask := by
    funext i
    have h₁ := congrArg (fun u : Vector => ((u i).val:ℤ)) h
    exact (addr_val s x c W (some i)).symm.trans
      (h₁.trans (addr_val s x c V (some i)))
  have he := (invariant _ (translation s x c) W).trans (invariant _ (translation s x c) V).symm
  rw [lowPhase,lowPhase,h] at he
  have hb : (addr s x c W).body = (addr s x c V).body := by
    change addressWords _ none = addressWords _ none
    rw [←addr_val s x c W,←addr_val s x c V]
    exact congrArg (fun i : Z => (i.val:ℤ)) (sub_left_inj.mp he)
  exact congrArg₂ (fun m b => AddressData.mk m s.key b) hm hb
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
