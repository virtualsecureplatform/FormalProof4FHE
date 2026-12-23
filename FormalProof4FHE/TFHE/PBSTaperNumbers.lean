module
public import FormalProof4FHE.TFHE.PBSTaperCode
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
open Margin (Quote usage)
open AngleCount (discount)
set_option exponentiation.threshold 10000
variable {n d k l m g a z : ℕ} {b c : ℚ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

theorem constant_cast (hk : k ≤ l) : (constantFee a k l m c:ℝ) =
    1/2^896 + (Precise.initial m + (c + AngleCount.reserve l + price a k l m)) := by
  unfold constantFee Precise.initial AngleCount.reserve Leaf.balance Parity.charge Folded.price price
  push_cast
  rw [begin_cast hk,last_cast]

theorem numeric (h : enough a k l m c b) (hg : g ≤ m) :
    1/2^896 + (Precise.initial g + (c + AngleCount.reserve l + price a k l g)) ≤ (b:ℝ) := by
  obtain ⟨_,hk,hl,_,hx⟩ := of_decide_eq_true h
  have hd := Rat.cast_le (K:=ℝ) |>.mpr hx
  rw [constant_cast (by omega)] at hd
  have hm : Precise.initial g ≤ Precise.initial m := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity))
  exact le_trans (add_le_add le_rfl (add_le_add hm (add_le_add le_rfl
    (add_le_add le_rfl (growth hg))))) hd
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
