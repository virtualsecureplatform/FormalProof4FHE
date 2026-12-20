module
public import FormalProof4FHE.TFHE.PBSMosaicGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

def radius (i : Index) : ℤ := if i.val < 630 then 285278208 else 262144
def count (i : Index) : ℕ := if i.val < 630 then 1114369 else 1025
def scale (i : Index) : ℤ := if i.val < 630 then 4 else 2
def units (i : Index) : ℤ := if i.val < 630 then 1 else 2

theorem cost : (∏ i : Index, ((count i:ℝ)/8388608)) ≤ 1/2^6956 := by
  rw [Fin.prod_univ_add (a := 630) (b := 394)]
  have ha (i : Fin 630) : count (i.castAdd 394) = 1114369 := ite_eq_left i.isLt
  have hb (i : Fin 394) : count (Fin.natAdd 630 i) = 1025 := by
    simp [count]
  simp only [ha,hb,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  norm_num

theorem permit (i : Index) (x y z δ : ℤ) (j : Point) (hd : |δ| ≤ 34)
    (hv : y ≡ x + 128 * (units i * j.val) + δ [ZMOD 2^32])
    (h : small (radius i) (scale i * y + z)) :
    small (radius i + 136) (scale i * x + z + 512*j.val) := by
  have hh : small 136 (-(scale i * δ)) := by
    refine ⟨_,?_,Int.ModEq.refl _⟩
    rw [abs_le] at hd ⊢
    unfold scale
    split <;> omega
  refine (h.add hh).of_eq ?_ le_rfl
  refine Int.ModEq.trans ?_ ((((hv.mul_left _).add_right z).add_right _).symm)
  apply congrArg (fun w : ℤ => w % 2^32)
  unfold scale units
  split <;> ring
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
