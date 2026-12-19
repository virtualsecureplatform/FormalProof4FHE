module
public import FormalProof4FHE.TFHE.PBSFiveMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant
variable (q : Choice) (p₁ p₂ p₃ p₄ : Trial)
variable (hk : p₁.addr.key = p₄.addr.key) (hl : p₂.addr.key = p₄.addr.key)
  (hm : p₃.addr.key = p₄.addr.key)
include hk hl hm
variable (i : RoundIdx) (x y z w : Stored)
local notation "A" => p₁.addr
local notation "B" => p₂.addr
local notation "C" => p₃.addr
local notation "D" => p₄.addr

theorem exact_cancel (h : vanishes q p₁ p₂ p₃ p₄ i x y z w)
    (U : Block) (j : Index) :
    exactMove q p₁ p₂ p₃ p₄ i x y z w U j =
      mix q (x false) (y false) (z false) (w false) j := by
  have hd (l : Row stock) : mix q (digits A i x l) (digits B i y l)
      (digits C i z l) (digits D i w l) = 0 := h l
  have he (b : Bool) (r : Fin stock.levels) (k : Index) :
      combo q (decompose stock.bgBits stock.levels (difference A i x) b r k)
        (decompose stock.bgBits stock.levels (difference B i y) b r k)
        (decompose stock.bgBits stock.levels (difference C i z) b r k)
        (decompose stock.bgBits stock.levels (difference D i w) b r k) = 0 :=
    congrFun (h (b,r)) k
  have hz (u : Poly) : mulPoly 0 u j = 0 := by simp [mulPoly_apply,convolution]
  simp only [exactMove,mix,ideal,product,hk,hl,hm,combo_linear,combo_sum,combo_map,hd,
    hz,combo_mul,he,zero_mul,Finset.sum_const_zero,add_zero]

theorem bounded_drift (h : vanishes q p₁ p₂ p₃ p₄ i x y z w)
    (U : Block) (j : Index) :
    small 408 (2*mix q (x false) (y false) (z false) (w false) j -
      2*moved q p₁ p₂ p₃ p₄ i x y z w U j) := by
  obtain ⟨d,hd,he⟩ := move_error q p₁ p₂ p₃ p₄ i x y z w U j
  rw [exact_cancel q p₁ p₂ p₃ p₄ hk hl hm i x y z w h] at he
  refine ⟨-2*d,by rw [abs_le] at hd ⊢;omega,?_⟩
  refine (Int.ModEq.sub_left _ (he.mul_left 2)).trans ?_
  rw [mul_add,sub_add_cancel_left,neg_mul]

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
