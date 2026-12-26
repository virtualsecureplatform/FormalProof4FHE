module
public import FormalProof4FHE.TFHE.PBSTentIndex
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

def value (d : Delta) (x : ℤ) := height 6 d.val * fee (res d x)
def cost (x : ℤ) := ∑ d : Delta, value d x

theorem both (d e : Delta) (hd : d ≠ e) (x : ℤ) :
    value d x + value e x ≤ cost x := by
  have h : (∑ i ∈ ({d,e} : Finset Delta), value i x) ≤ cost x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hd] at h
  exact h

theorem covered (d : Delta) (z : ℤ) (hz : -306688 ≤ z ∧ z ≤ 306688) :
    (height 6 d.val:ℤ) * (2*(284416-z.natAbs) + tri 22272 z) ≤
      cost (z+d.val*262144) := by
  obtain ⟨u,hu,he⟩ := flank z
  let e := index (d.val+u)
  have hh := both d e (distinct d u hu) (z+d.val*262144)
  have hm : res d (z+d.val*262144) = z := by
    rw [res,add_sub_cancel_right,small z (by omega)]
  have hn : res e (z+d.val*262144) = z-u*262144 := near d z u hz hu
  unfold value at hh
  rw [hm,hn] at hh
  have hp := Nat.mul_le_mul_right (fee (z-u*262144)) (nearby d u hu)
  change height 6 d.val * _ ≤ 2*height 6 e.val * _ at hp
  have h₁ := (Nat.cast_le (α := ℤ)).mpr hp
  have h₂ := (Nat.cast_le (α := ℤ)).mpr hh
  push_cast at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (height 6 d.val))]

theorem cost_mod (x y : ℤ) (h : x ≡ y [ZMOD 2^32]) : cost x = cost y :=
  Finset.sum_congr rfl fun d _ => by rw [value,value,res,res,wrap _ _ (h.sub_right _)]
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
