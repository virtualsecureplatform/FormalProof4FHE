module
public import FormalProof4FHE.TFHE.PBSDiagonalPack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
theorem equal_approx {a c : ℤ} (ht : Rectangle.tag a = Rectangle.tag c)
    (hs : signs a = signs c) : approx a = approx c := by
  rw [approx,approx,←signedDigit_sum,←signedDigit_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * Words.gadget 2 7 i) ?_
  have he := congrArg₂ Rectangle.decode (congrFun ht i) (congrFun hs i)
  exact (Rectangle.decoded _ (digit_interval a i)).symm.trans
    (he.trans (Rectangle.decoded _ (digit_interval c i)))

theorem single {y a c u s : ℤ} {e f : Fin 22272}
    (ha : residue a u)
    (hc : residue c s)
    (ht : Rectangle.tag a = Rectangle.tag c)
    (he : record a y u e ha = record c y s f hc) :
    a - e.val ≡ c - f.val [ZMOD 2^32] := by
  have hs : signs a = signs c := congrArg Prod.fst he
  have hm : (slot y u e).toNat = (slot y s f).toNat := congrArg (fun x => x.2.val) he
  have hp := limits y u e ⟨ha.1,ha.2.1⟩
  have hq := limits y s f ⟨hc.1,hc.2.1⟩
  obtain ⟨_,hl⟩ := inject (show slot y u e = slot y s f by omega)
  have hn := equal_approx ht hs
  have hu := ha.2.2
  have hv := hc.2.2
  rw [Int.ModEq] at hu hv ⊢
  omega

def mark (loop : Bool) (x y : Space) :=
  if loop then label x y + label x x else label x y

def answer (x y : Space) (e : Offset) (i : Suffix) : Ticket :=
  let h := Smooth.residual (Rectangle.pair x y i)
  record (Rectangle.pair x y i) (y i).val h.choose (e i) h.choose_spec

theorem read {loop : Bool} {x z y : Space} {e f : Offset}
    (ht : mark loop x y = mark loop z y) (he : answer x y e = answer z y f) :
    x+widen e = z+widen f := by
  funext i
  have hf : Rectangle.pair x y i - (e i).val ≡
      Rectangle.pair z y i - (f i).val [ZMOD 2^32] := by
    cases loop with
    | false =>
      exact single (y := (y i).val) (a := Rectangle.pair x y i) (c := Rectangle.pair z y i) (e := e i) (f := f i) (ha := (Smooth.residual _).choose_spec)
        (hc := (Smooth.residual _).choose_spec) (congrFun ht i) (congrFun he i)
    | true =>
      obtain ⟨u,hu⟩ := Smooth.residual (Rectangle.pair x x i)
      obtain ⟨v,hv⟩ := Smooth.residual (Rectangle.pair z z i)
      exact decode (y := (y i).val) (a := Rectangle.pair x y i) (c := Rectangle.pair z y i) (e := e i) (f := f i) (b := Rectangle.pair x x i) (d := Rectangle.pair z z i) (by unfold Rectangle.pair;ring) (by unfold Rectangle.pair;ring)
        (Smooth.residual _).choose_spec hu (Smooth.residual _).choose_spec hv
        (congrFun ht i) (congrFun he i)
  have hl := plus_word x e i
  have hr := plus_word z f i
  apply Fin.ext
  simp only [Rectangle.pair,Int.ModEq] at hf hl hr
  omega
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
