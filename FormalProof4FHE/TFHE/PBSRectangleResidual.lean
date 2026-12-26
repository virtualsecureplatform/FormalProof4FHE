module
public import FormalProof4FHE.TFHE.PBSRectangleEncode
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
/-- The signed low slots force the four expansions to agree modulo
2^19. Four half-open rounding intervals leave a strictly smaller
possible discrepancy, so the residuals balance as integers. -/
theorem residual_eq (a b c d u v w z : ℤ) (ha : alternating a b c d = 0)
    (ht : tag a - tag b - tag c + tag d = 0)
    (hu : -131072 ≤ u ∧ u < 131072 ∧ a - expandedWord a 2 7 ≡ u [ZMOD 2^32])
    (hv : -131072 ≤ v ∧ v < 131072 ∧ b - expandedWord b 2 7 ≡ v [ZMOD 2^32])
    (hw : -131072 ≤ w ∧ w < 131072 ∧ c - expandedWord c 2 7 ≡ w [ZMOD 2^32])
    (hz : -131072 ≤ z ∧ z < 131072 ∧ d - expandedWord d 2 7 ≡ z [ZMOD 2^32]) :
    alternating u v w z = 0 := by
  have hh := ((hu.2.2.sub hv.2.2).sub hw.2.2).add hz.2.2
  rw [show a - expandedWord a 2 7 - (b - expandedWord b 2 7) -
      (c - expandedWord c 2 7) + (d - expandedWord d 2 7) =
      alternating a b c d - alternating (expandedWord a 2 7) (expandedWord b 2 7)
      (expandedWord c 2 7) (expandedWord d 2 7) by unfold alternating;ring,ha,
      expanded a b c d ht] at hh
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp hh
  unfold alternating
  omega

theorem incident (x y : Space) (d e : Offset) (i : Suffix) (u : ℤ)
    (hu : pair x y i - expandedWord (pair x y i) 2 7 ≡ u [ZMOD 2^32]) :
    pair (x+widen d) (y+widen e) i ≡
      expandedWord (pair x y i) 2 7 + (u + 175616 - (d i).val - (e i).val) - 175616 [ZMOD 2^32] := by
  refine ((plus_word x d i).neg.sub (plus_word y e i)).trans ?_
  refine Int.ModEq.trans ?_ (((((hu.add_right 175616).sub_right _).sub_right _).add_left _).sub_right _)
  apply congrArg (fun z : ℤ => z % 2^32)
  unfold pair
  ring
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
