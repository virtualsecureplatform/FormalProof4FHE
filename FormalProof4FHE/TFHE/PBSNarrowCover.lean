module
public import FormalProof4FHE.TFHE.PBSNarrowResidual
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

/-- A witness for the three uniform quantities uses the exact four
digits and balanced residuals. The two probe columns differ by
only one grid discrepancy, shared across both neighbor columns. -/
theorem cover (x x' y y' w : Space) (d e : Offset) (h : rect x x' y y')
    (hw : ∀ i, ∃ δ : ℤ, |δ| ≤ 98 ∧
      ((w i).val:ℤ) ≡ (x' i).val - ((x i).val:ℤ) + δ [ZMOD 2^32]) :
    covered (x+(y+widen d)) (x+(y'+widen e)) w := by
  have hz (i) : alternating (pair x y i) (pair x' y i) (pair x y' i) (pair x' y' i) = 0 :=
    by unfold alternating Rectangle.pair;ring
  choose t ht hu hv using fun i =>
    Rectangle.recover (pair x y i) (pair x' y i) (pair x y' i) (pair x' y' i)
      (by rw [hz i]) (congrFun h i)
  choose a ha using fun i => Smooth.residual (pair x y i)
  choose b hb using fun i => Smooth.residual (pair x' y i)
  choose c hc using fun i => Smooth.residual (pair x y' i)
  choose z hx using fun i => Smooth.residual (pair x' y' i)
  choose f hf hg using hw
  have he (i) : alternating (part (a i) 0 d i) (part (b i) (f i) d i)
      (part (c i) 0 e i) (part (z i) (f i) e i) = 0 := by
    have H := Rectangle.residual_eq _ _ _ _ _ _ _ _ (hz i) (congrFun h i) (ha i) (hb i)
      (hc i) (hx i)
    unfold alternating at H
    unfold alternating part
    omega
  choose p hp using fun i => position_exists _ _ _ _
    (range (ha i).1 (ha i).2.1 (by decide : |(0:ℤ)| ≤ 98) d i)
    (range (hb i).1 (hb i).2.1 (hf i) d i)
    (range (hc i).1 (hc i).2.1 (by decide : |(0:ℤ)| ≤ 98) e i)
    (range (hx i).1 (hx i).2.1 (hf i) e i) (he i)
  refine ⟨fun i => (t i,p i),fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simp only [target,ht,hp]
    exact incident _ _ _ _ _ (ha i).2.2
  · simp only [target,hu,hp]
    exact other _ _ _ _ _ _ _ _ (hb i).2.2 (hg i)
  simp only [target,hv,hp]
  exact incident _ _ _ _ _ (hc i).2.2

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
