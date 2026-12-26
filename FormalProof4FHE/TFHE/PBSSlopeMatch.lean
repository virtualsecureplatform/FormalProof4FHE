module
public import FormalProof4FHE.TFHE.PBSSlopeCapture
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
abbrev Span := Fin 306688
abbrev Limits := Span × Span

def matchesAt (d : Delta) (p : Limits) (x x' : Word) : Prop :=
  (x'.val:ℤ) - x.val ≡ (d.val:ℤ)*262144 + ((p.1.val:ℤ) - p.2.val) [ZMOD 2^32]

def region (s t : ℤ) (x x' y : Word) :=
  ∃ c : Pieces s t, ∃ p : Limits, matchesAt (code s t) p x x' ∧
    -((x.val:ℤ)) - y.val ≡ start c + (p.1.val:ℤ) - 175616 [ZMOD 2^32]

theorem moved (x y : Space) (d e : Offset) (i : Suffix) :
    ∃ w : Span, Rectangle.pair (x+widen d) (y+widen e) i ≡
      expandedWord (Rectangle.pair x y i) 2 7 + (w.val:ℤ) - 175616 [ZMOD 2^32] := by
  obtain ⟨u,hu,hh,he⟩ := Smooth.residual (Rectangle.pair x y i)
  let r := u+175616-(d i).val-(e i).val
  have hr : 0 ≤ r ∧ r < 306688 := by unfold r;omega
  refine ⟨⟨r.toNat,by omega⟩,?_⟩
  simp only [Int.toNat_of_nonneg hr.1]
  exact incident x y d e i u he

theorem match_word (x x' y w : Space) (d d' e : Offset)
    (h : rect x x' y w) (i : Suffix) :
    region (Rectangle.pair x w i) (Rectangle.pair x' w i)
      ((x+widen d) i) ((x'+widen d') i) ((y+widen e) i) := by
  have ht := congrFun h i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Rectangle.label] at ht
  obtain ⟨c,hc,hg⟩ := capture (by unfold alternating Rectangle.pair;ring) ht
  obtain ⟨u,hu⟩ := moved x y d e i
  obtain ⟨v,hv⟩ := moved x' y d' e i
  refine ⟨c,(u,v),?_,?_⟩
  · have he := hu.sub hv
    unfold matchesAt
    unfold Rectangle.pair at he hg ⊢
    norm_num only [Int.ModEq] at he hg ⊢
    omega
  rw [hc]
  exact hu
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
