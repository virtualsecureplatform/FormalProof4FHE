module
public import FormalProof4FHE.TFHE.PBSAddressWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
def radius (k : Secret) : ℝ :=
  ((lowWeight k.1:ℝ)+1)/131072 + (ternaryWeight k.2:ℝ)/32768

theorem weighted {ι : Type} [Fintype ι] (x w : ι → ℤ) (d : ℕ) :
    |∑ i, (w i:ℝ) * roundingError (x i) d| ≤
      ((∑ i, (w i).natAbs:ℕ):ℝ) * halfStep d := by
  rw [← sum_abs,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (roundingError_le _ _) (abs_nonneg _)

theorem switch_le (k : Secret) (a : SwitchData stock)
    (hp : ∀ i, a.prefixKey i = selector (k.1 i))
    (hs : ∀ i, a.suffixKey i = ((k.2 i).val:ℤ)-1) :
    |switchError a| ≤ radius k := by
  have hx := weighted a.prefixMask a.prefixKey (32-stock.lowBits)
  have hy := weighted a.suffix a.suffixKey (32-stock.ksRows*stock.ksBits)
  have hb := roundingError_le a.body (32-stock.lowBits)
  unfold switchError
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^32)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hx hb)) hy)) (by positivity : (0:ℝ) ≤ 2^32)).trans_eq ?_
  have h1 : ∑ i, (a.prefixKey i).natAbs = lowWeight k.1 := by
    simp only [hp,lowWeight]
    rfl
  have h2 : ∑ i, (a.suffixKey i).natAbs = ternaryWeight k.2 := by
    simp only [hs,ternaryWeight]
  rw [h1,h2,show halfStep (32-stock.lowBits) = 32768 from rfl,
    show halfStep (32-stock.ksRows*stock.ksBits) = 131072 from rfl,radius]
  push_cast
  ring
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
