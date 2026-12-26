module
public import FormalProof4FHE.TFHE.PBSFoldedTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
open Signed (Fingerprint marks)
def location (reuse : Bool) (a : Cipher) (p : Fingerprint) (i : Suffix) :=
  152696 - (if reuse then 0 else Five.word (rearAt i) a) -
    expandedWord (Five.word (rearAt i) (Smooth.representative p)) 2 7

theorem contain (reuse : Bool) (x a : Cipher) (p : Fingerprint)
    (h : marks (History.combine reuse x a) = p) (d : Noise) :
    window (location reuse a p) (scale reuse (suffix x) + spread d) := by
  intro i
  let j := rearAt i
  let c := History.combine reuse x a
  obtain ⟨e,he,hh,hu⟩ := Smooth.residual (Five.word j c)
  rw [represented _ _ h] at hu
  refine ⟨e+152696-(d i).val,?_,?_,?_⟩
  · omega
  · omega
  have hv : Five.word j c ≡ -((suffix x i).val:ℤ) -
      (if reuse then ((suffix x i).val:ℤ) else Five.word j a) [ZMOD 2^32] := by
    cases reuse <;> exact Layer.entry_nand _ _ _
  refine ((pushed reuse (suffix x) d i).sub_left _).trans ?_
  refine Int.ModEq.trans ?_ (((hv.symm.sub_right _).trans hu).add_right 152696 |>.sub_right _)
  apply congrArg (fun z : ℤ => z % 2^32)
  unfold location j
  cases reuse <;> norm_num [factor] <;> ring
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
