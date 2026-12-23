module
public import FormalProof4FHE.TFHE.PBSBundleRange
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)

open Smooth (Space suffix band)
open CellShift (Noise spread)

def location (reuse : Bool) (a x : Cipher) (i : Suffix) : ℤ :=
  153207 + 262144 * Tail.offset 2 7 - 262144 * start (rearAt i) x -
    (if reuse then 0 else Five.word (rearAt i) a)

def window (w : Suffix → ℕ) (z : Suffix → ℤ) (x : Space) :=
  ∀ i, band (w (rearAt i)) (z i - (x i).val)

def cover (cs : List Cipher) (reuse : Bool) (a : Cipher) (y : Space) :=
  ∃ c : Choice (Priority.reduce cs).chosen,
    window (breadth c) (location reuse a (rep cs c)) y

theorem contain (cs : List Cipher) (reuse : Bool) (x a : Cipher)
    (h : (Priority.reduce cs).stuck (History.combine reuse x a)) (d : Noise) :
    cover cs reuse a (Folded.scale reuse (suffix x) + spread d) := by
  let c := History.combine reuse x a
  let s := (Priority.reduce cs).chosen
  refine ⟨record s c,fun i => ?_⟩
  let j := rearAt i
  have hi := within j c (d i)
  refine ⟨_,hi.1,hi.2.trans_le (Int.ofNat_le.mpr (breadth_le s c j)),?_⟩
  have hv : Five.word j c ≡ -((suffix x i).val:ℤ) -
      (if reuse then ((suffix x i).val:ℤ) else Five.word j a) [ZMOD 2^32] := by
    cases reuse <;> exact Layer.entry_nand _ _ _
  have hu : Five.word j c + 262144 * Tail.offset 2 7 + 131072 ≡
      shifted (Five.word j c) [ZMOD 2^32] := by
    norm_num [shifted,Int.ModEq]
  refine ((CellShift.pushed reuse (suffix x) d i).sub_left _).trans ?_
  refine Int.ModEq.trans ?_ ((((hv.symm.add_right _).add_right _).trans hu).sub_right
    (262144 * start j c) |>.add_right 22135 |>.sub_right _)
  apply congrArg (fun z : ℤ => z % 2^32)
  unfold location s j
  rw [anchor _ _ h]
  cases reuse <;> norm_num [Fiber.factor] <;> ring
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
