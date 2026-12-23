module
public import FormalProof4FHE.TFHE.PBSTritTicket
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Trit
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Diagonal (mark)
def answer (loop : Bool) (x y : Space) (e : Offset) (i : Suffix) : Ticket :=
  let h := Smooth.residual (Rectangle.pair x y i)
  record loop (Rectangle.pair x y i) (y i).val h.choose (e i) h.choose_spec

theorem read {loop : Bool} {x z y : Space} {e f : Offset}
    (ht : mark loop x y = mark loop z y) (he : answer loop x y e = answer loop z y f) :
    x+widen e = z+widen f := by
  funext i
  have hf : Rectangle.pair x y i - (e i).val ≡
      Rectangle.pair z y i - (f i).val [ZMOD 2^32] := by
    cases loop with
    | false =>
      exact plain (y := (y i).val) (a := Rectangle.pair x y i) (c := Rectangle.pair z y i) (e := e i) (f := f i) (ha := (Smooth.residual _).choose_spec)
        (hc := (Smooth.residual _).choose_spec) (congrFun ht i) (congrFun he i)
    | true =>
      obtain ⟨u,hu⟩ := Smooth.residual (Rectangle.pair x x i)
      obtain ⟨v,hv⟩ := Smooth.residual (Rectangle.pair z z i)
      exact doubled (y := (y i).val) (a := Rectangle.pair x y i) (c := Rectangle.pair z y i) (e := e i) (f := f i) (b := Rectangle.pair x x i) (d := Rectangle.pair z z i) (by unfold Rectangle.pair;ring) (by unfold Rectangle.pair;ring)
        (Smooth.residual _).choose_spec hu (Smooth.residual _).choose_spec hv
        (congrFun ht i) (congrFun he i)
  have hl := plus_word x e i
  have hr := plus_word z f i
  apply Fin.ext
  simp only [Rectangle.pair,Int.ModEq] at hf hl hr
  omega
end Circuit.Trit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
