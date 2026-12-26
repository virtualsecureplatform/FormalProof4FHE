module
public import FormalProof4FHE.TFHE.PBSRectangleResidual
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
abbrev Book := Suffix → Code × Places

def target (t : Book) (j : Quad → Fin 4) (p : ℤ × ℤ × ℤ → ℤ) (i : Suffix) :=
  reconstruct (t i).1 j + p (positions (t i).2) - 175616

def allowed (t : Book) (x x' y y' : Space) :=
  (∀ i, pair x y i ≡ target t Prod.fst Prod.fst i [ZMOD 2^32]) ∧
  (∀ i, pair y x' i ≡ target t (fun q => q.2.1) (fun q => q.2.1) i [ZMOD 2^32]) ∧
  (∀ i, pair x y' i ≡ target t (fun q => q.2.2.1) (fun q => q.2.2) i [ZMOD 2^32])

theorem cover (x x' y y' : Space) (h : rect x x' y y') (d d' e e' : Offset) :
    ∃ t, allowed t (x+widen d) (x'+widen d') (y+widen e) (y'+widen e') := by
  have hz (i) : alternating (pair x y i) (pair x' y i) (pair x y' i) (pair x' y' i) = 0 :=
    by unfold alternating pair;ring
  choose t ht hu hv using fun i =>
    recover (pair x y i) (pair x' y i) (pair x y' i) (pair x' y' i) (by rw [hz i]) (congrFun h i)
  choose a ha using fun i => Smooth.residual (pair x y i)
  choose b hb using fun i => Smooth.residual (pair x' y i)
  choose c hc using fun i => Smooth.residual (pair x y' i)
  choose z hx using fun i => Smooth.residual (pair x' y' i)
  let B (u : ℤ) (v w : Offset) (i : Suffix) := u + 175616 - (v i).val - (w i).val
  have hbnd (u : ℤ) (h₁ : -131072 ≤ u) (h₂ : u < 131072) (v w : Offset) (i : Suffix) :
      0 ≤ B u v w i ∧ B u v w i < 306688 := by unfold B;omega
  have he (i) : alternating (B (a i) d e i) (B (b i) d' e i)
      (B (c i) d e' i) (B (z i) d' e' i) = 0 := by
    have H := residual_eq _ _ _ _ _ _ _ _ (hz i) (congrFun h i) (ha i) (hb i) (hc i) (hx i)
    unfold alternating at H
    unfold alternating B
    omega
  choose p hp using fun i => position_exists _ _ _ _
    (hbnd _ (ha i).1 (ha i).2.1 _ _ _) (hbnd _ (hb i).1 (hb i).2.1 _ _ _)
    (hbnd _ (hc i).1 (hc i).2.1 _ _ _) (hbnd _ (hx i).1 (hx i).2.1 _ _ _) (he i)
  refine ⟨fun i => (t i,p i),fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simp only [target,ht,hp]
    exact incident _ _ _ _ _ _ (ha i).2.2
  · simp only [target,hu,hp]
    rw [show pair (y+widen e) (x'+widen d') i = pair (x'+widen d') (y+widen e) i by
      unfold pair;ring]
    exact incident _ _ _ _ _ _ (hb i).2.2
  simp only [target,hv,hp]
  exact incident _ _ _ _ _ _ (hc i).2.2
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
