module
public import FormalProof4FHE.TFHE.PBSCellShiftScale
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Smooth
theorem slice_bound (z : ℤ) :
    (𝔼 x : Word, flag (band 284280 (z-x.val))) ≤ 284280/4294967296 := by
  let P := fun (i : Fin 284280) (x : Word) => z - x.val ≡ i.val [ZMOD 2^32]
  have hu (i : Fin 284280) : (𝔼 x, flag (P i x)) ≤ 1/Fintype.card Word := by
    apply Five.unique_bound
    intro x y hx hy
    apply Fin.ext
    norm_num [P,Word,Int.ModEq] at hx hy
    omega
  refine le_trans ?_ ((Four.sum_bound P hu).trans ?_)
  · refine Finset.expect_le_expect fun x _ => monoFlag ?_
    rintro ⟨e,hg,hl,he⟩
    refine ⟨⟨e.toNat,by omega⟩,?_⟩
    simpa only [P,Int.toNat_of_nonneg hg] using he
  norm_num [Word]

def window (z : Suffix → ℤ) (x : Space) :=
  ∀ i, band 284280 (z i - (x i).val)

set_option exponentiation.threshold 18000 in
theorem window_bound (z : Suffix → ℤ) : (𝔼 x, flag (window z x)) ≤ volume := by
  refine (product_flag _ _ (fun i => slice_bound (z i))).trans ?_
  rw [Fintype.card_fin,show switched stock = 394 by rfl]
  exact le_rfl

open Signed (Fingerprint marks)
def location (reuse : Bool) (a : Cipher) (p : Fingerprint) (i : Suffix) :=
  153208 - (if reuse then 0 else Five.word (rearAt i) a) -
    expandedWord (Five.word (rearAt i) (Smooth.representative p)) 2 7

theorem contain (reuse : Bool) (x a : Cipher) (p : Fingerprint)
    (h : marks (History.combine reuse x a) = p) (d : Noise) :
    window (location reuse a p) (Folded.scale reuse (suffix x) + spread d) := by
  intro i
  let j := rearAt i
  let c := History.combine reuse x a
  obtain ⟨e,he,hh,hu⟩ := Smooth.residual (Five.word j c)
  rw [represented _ _ h] at hu
  refine ⟨e+153208-(d i).val,?_,?_,?_⟩
  · omega
  · omega
  have hv : Five.word j c ≡ -((suffix x i).val:ℤ) -
      (if reuse then ((suffix x i).val:ℤ) else Five.word j a) [ZMOD 2^32] := by
    cases reuse <;> exact Layer.entry_nand _ _ _
  refine ((pushed reuse (suffix x) d i).sub_left _).trans ?_
  refine Int.ModEq.trans ?_ (((hv.symm.sub_right _).trans hu).add_right 153208 |>.sub_right _)
  apply congrArg (fun z : ℤ => z % 2^32)
  unfold location j
  cases reuse <;> norm_num [factor] <;> ring
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
