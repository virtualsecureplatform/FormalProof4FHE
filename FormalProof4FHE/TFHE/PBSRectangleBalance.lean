module
public import FormalProof4FHE.TFHE.PBSRectangleCarry
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
theorem balanced (a b c d : ℤ) (hu : alternating a b c d ≡ 0 [ZMOD 2^32])
    (h : tag a - tag b - tag c + tag d = 0) (r : Fin 7) :
    (if r.val = 6 then diff a b c d r % 4 = 0 else diff a b c d r = 0) := by
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := Smooth.residual a
  obtain ⟨v,hv₁,hv₂,hv₃⟩ := Smooth.residual b
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := Smooth.residual c
  obtain ⟨x,hx₁,hx₂,hx₃⟩ := Smooth.residual d
  have ht := hu.sub (((hu₃.sub hv₃).sub hw₃).add hx₃)
  unfold alternating at ht
  rw [show a-b-c+d- (a - expandedWord a 2 7 - (b - expandedWord b 2 7) -
      (c - expandedWord c 2 7) + (d - expandedWord d 2 7)) =
      alternating (expandedWord a 2 7) (expandedWord b 2 7)
      (expandedWord c 2 7) (expandedWord d 2 7) by unfold alternating;ring,expanded a b c d h] at ht
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp ht.symm
  let f (j : Fin 7) := diff a b c d j / 2
  have he : ∑ j, f j * 4^j.val = 2*4^6*k := by
    unfold f
    norm_num at hk ⊢
    omega
  have hf := carries 6 f k (digit_bound a b c d) he r
  have hz : diff a b c d r % 2 = 0 := (even_of_tag a b c d h r).1
  unfold f at hf
  split at hf <;> split <;> omega
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
