module
public import FormalProof4FHE.TFHE.PBSSlopeRealize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
def start {a b : ℤ} (p : Pieces a b) :=
  ∑ i, Rectangle.val (p i).1.1 * Words.gadget 2 7 i

theorem capture {a b s t : ℤ} (hu : alternating a b s t = 0)
    (h : Rectangle.tag a - Rectangle.tag b - Rectangle.tag s + Rectangle.tag t = 0) :
    ∃ p : Pieces s t, start p = expandedWord a 2 7 ∧
      expandedWord a 2 7 - expandedWord b 2 7 ≡ (code s t).val * 262144 [ZMOD 2^32] := by
  obtain ⟨u,h₁,h₂,h₃⟩ := Smooth.residual a
  obtain ⟨v,k₁,k₂,k₃⟩ := Smooth.residual b
  obtain ⟨w,l₁,l₂,l₃⟩ := Smooth.residual s
  obtain ⟨z,m₁,m₂,m₃⟩ := Smooth.residual t
  have hr := residual_eq a b s t u v w z hu h ⟨h₁,h₂,h₃⟩ ⟨k₁,k₂,k₃⟩ ⟨l₁,l₂,l₃⟩ ⟨m₁,m₂,m₃⟩
  let p : Pieces s t := fun i =>
    ⟨(idx a i,idx b i),(Rectangle.pack a b s t (by rw [hu]) h i).property⟩
  refine ⟨p,?_,Int.ModEq.trans ?_ (gap s t)⟩
  · simp only [start,p,val_idx,signedDigit_sum]
  have he := ((h₃.sub k₃).sub l₃).add m₃
  unfold alternating at hu hr
  norm_num [Int.ModEq] at he ⊢
  omega
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
