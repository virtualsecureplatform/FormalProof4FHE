module
public import FormalProof4FHE.TFHE.PBSSpectralTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (s : Setup stock) (t : Twiddles)

def offset : Family := fun i r j =>
  if r.1 = false ∧ j = 0 then selector (s.key i)*Words.gadget stock.bgBits stock.levels r.2 else 0

def heavy (R : RingTape) := maskCap < squares (field (offset s) R)

theorem masks (R : RingTape) (x : Errors stock) (i : RoundIdx) :
    column (selector (s.key i))
      ((Precise.numerical t (withRing s R)).generated i ((withRing s R).block x i)) false =
      field (offset s) R i := by
  funext r j
  simp only [column,Numerical.generated,Pi.add_apply,bodies,Setup.block,encryptZero,
    Bool.false_eq_true,ite_false,add_zero,withRing,field,offset,Prod.mk.eta]

theorem cmux (i : RoundIdx) (a : AddressData stock) (old : Stored) (rows : KeyBlock stock)
    (j : Index) :
    |((t.library stock).error i a old rows false j:ℝ)| ≤
      allowance (Fourier.digits a i old) (column (selector (a.key i)) rows false) := by
  by_cases hs : skip a i = true
  · simpa only [Library.error,hs,ite_true,Pi.zero_apply,Int.cast_zero,abs_zero] using
      allowance_nonneg (Fourier.digits a i old) (column (selector (a.key i)) rows false)
  rw [Library.error,ite_eq_right hs]
  exact fused _ _ (digits_small a i old) (fun _ _ => signed_small _) j t
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
