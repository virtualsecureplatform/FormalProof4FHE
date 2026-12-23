module
public import FormalProof4FHE.TFHE.PBSTentSlice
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

open Slope (start Pieces)

theorem interval (s t : ℤ) (x y w : Word) (z : ℤ) (hz : z.natAbs ≤ 284416)
    (he : (y.val:ℤ)-x.val ≡ z+(Slope.code s t).val*262144 [ZMOD 2^32])
    (h : window s t x y w) :
    ∃ c : Pieces s t, within x (start c + max z 0 - 153344) z w := by
  obtain ⟨c,u,v,h₁,h₂,h₃,h₄,hd,hu⟩ := h
  have hg : u-v = z := by
    have hh := hd.symm.trans he
    norm_num [Int.ModEq] at hh
    omega
  let a := u + 153344 - max z 0
  have ha : 0 ≤ a ∧ a.toNat < 284416-z.natAbs := by unfold a;omega
  refine ⟨c,⟨a.toNat,ha.2⟩,?_⟩
  simp only [Int.toNat_of_nonneg ha.1]
  rw [show start c + max z 0 - 153344 + a = start c + u by unfold a;ring]
  exact hu

theorem region (s t : ℤ) (x y : Word) :
    (𝔼 w, flag (window s t x y w)) ≤ mean x y := by
  by_cases h : ∃ w, window s t x y w
  · obtain ⟨w,c,u,v,hl,hu,hk,hv,he,_⟩ := h
    let z := u-v
    have hz : z.natAbs ≤ 284416 := by unfold z;omega
    let P := fun (p : Pieces s t) => within x (start p + max z 0 - 153344) z
    refine (Finset.expect_le_expect fun w _ => monoFlag (interval s t x y w z hz he)).trans ?_
    refine (Four.sum_bound P (fun p => band x _ z hz)).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Slope.size s t))
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hz)) (by norm_num)))
      (payment x y (Slope.code s t) z he hz)
  simp only [not_exists.mp h _,flag_false not_false,Fintype.expect_const]
  exact mean_nonneg _ _
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
