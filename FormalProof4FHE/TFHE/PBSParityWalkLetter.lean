module
public import FormalProof4FHE.TFHE.PBSSixteenthStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

open Letters (Alphabet raw letter)

abbrev Bit := ZMod 2

def image (a : Alphabet) := (red (Letters.raw a).1,red (Letters.raw a).2)

theorem zero : image 0 = (0,1) := by decide +kernel
theorem one : image 1 = (1,0) := by decide +kernel
theorem two : image 2 = (0,0) := by decide +kernel
theorem three : image 3 = (-1,0) := by decide +kernel

def ways : ℕ → Bit → Bit → ℕ
  | 0, x, y => if (0,0) = (x,y) then 1 else 0
  | r+1, x, y => ways r x (y-1) + ways r (x-1) y + ways r x y + ways r (x+1) y

theorem count (r : ℕ) (x y : Bit) : (preimage image r (x,y)).card = ways r x y := by
  induction r generalizing x y with
  | zero =>
    by_cases h : ((0,0) : Bit × Bit) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [ways,preimage,displacement,show (0 : Bit × Bit) = (0,0) from rfl]
    simp [ways,preimage,displacement,show (0 : Bit × Bit) ≠ (x,y) from h,h]
  | succ r ih =>
    rw [PhaseSum.counts,Fin.sum_univ_four,zero,one,two,three]
    simp only [Prod.mk_sub_mk,sub_zero,sub_neg_eq_add,ih,ways]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem worst : ∀ x y : Bit, ways 5 x y ≤ 272 := by decide +kernel

theorem image_bound : fibres image 5 272 := by
  rintro ⟨x,y⟩
  exact (count _ x y).trans_le (worst x y)
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
