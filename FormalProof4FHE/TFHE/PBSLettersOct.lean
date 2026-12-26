module
public import FormalProof4FHE.TFHE.PBSLettersAlphabet
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

def ways : ℕ → Oct → Oct → ℕ
  | 0, x, y => if (0,0) = (x,y) then 1 else 0
  | r+1, x, y => ways r x (y-1) + ways r (x-1) y + ways r x y + ways r (x+1) y

theorem count (r : ℕ) (x y : Oct) : (preimage oct r (x,y)).card = ways r x y := by
  induction r generalizing x y with
  | zero =>
    by_cases h : ((0,0) : Oct × Oct) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [ways,preimage,displacement,show (0 : Oct × Oct) = (0,0) from rfl]
    simp [ways,preimage,displacement,show (0 : Oct × Oct) ≠ (x,y) from h,h]
  | succ r ih =>
    rw [PhaseSum.counts,Fin.sum_univ_four,zero,one,two,three]
    simp only [Prod.mk_sub_mk,sub_zero,sub_neg_eq_add,ih,ways]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem worst : ∀ x y : Oct, ways 4 x y ≤ 28 := by decide +kernel

theorem oct_bound : fibres oct 4 28 := by
  rintro ⟨x,y⟩
  exact (count _ x y).trans_le (worst x y)
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
