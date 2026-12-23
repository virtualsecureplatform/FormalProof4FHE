module
public import FormalProof4FHE.TFHE.PBSMarginNorm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
variable (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block)

def delta : Row stock → Poly := fun r j =>
  if r.1 = false ∧ j = 0 then selector (a.key i)*Words.gadget stock.bgBits stock.levels r.2 else 0

theorem mask_column :
    column (selector (a.key i))
      ((Precise.numerical t s).generated i (blockAt s x i W)) false = columnAt (delta a i) W := by
  funext r j
  simp only [column,Numerical.generated,Pi.add_apply,bodies,blockAt,encryptZero,
    Bool.false_eq_true,ite_false,add_zero,columnAt,delta,Prod.mk.eta]

theorem eight (h : ¬large (delta a i) W) (j : Index) :
    |(Precise.numerical t s).cmux i a old
      ((Precise.numerical t s).generated i (blockAt s x i W)) false j| ≤ 8 := by
  have hm : ∀ r j, |(Fourier.digits a i old r j:ℝ)| ≤ 32 := by
    intro r k
    have he := Fourier.digits_small a i old r k
    rw [show maxDigit stock = 32 by decide +kernel] at he
    exact_mod_cast he
  have he := Spectral.cmux t i a old ((Precise.numerical t s).generated i (blockAt s x i W)) j
  rw [mask_column] at he
  have hu : |(Precise.numerical t s).cmux i a old
      ((Precise.numerical t s).generated i (blockAt s x i W)) false j| < 9 := by
    exact_mod_cast (he.trans_lt (amplitude _ _ (magnitude _ hm) (le_of_not_gt h)))
  omega
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
