module
public import FormalProof4FHE.TFHE.PBSAngleCountSelf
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

/-- Only the neighbors carry full smoothing offsets. A probe
difference needs at most 98 units for grid rounding and arithmetic. -/
abbrev Places := Choice 284612

def positions (q : Places) : ℤ × ℤ × ℤ :=
  let u : ℤ := 284611 - (q.2.1.val:ℤ)
  let x : ℤ := q.2.2.1.val
  let y : ℤ := q.2.2.2.val
  if q.1 then (x,x+u,y) else (x+u,x,y+u)

theorem position_exists (a b c d : ℤ) (ha : 0 ≤ a ∧ a < 284612)
    (hb : 0 ≤ b ∧ b < 284612) (hc : 0 ≤ c ∧ c < 284612)
    (hd : 0 ≤ d ∧ d < 284612) (h : alternating a b c d = 0) :
    ∃ q : Places, positions q = (a,b,c) := by
  unfold alternating at h
  by_cases he : a ≤ b
  · let j : Fin 284612 := ⟨(284611-(b-a)).toNat,by omega⟩
    have hj : (j.val:ℤ) = 284611-(b-a) := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨true,j,⟨a.toNat,by omega⟩,⟨c.toNat,by omega⟩⟩,?_⟩
    simp only [positions,↓reduceIte,Prod.mk.injEq]
    omega
  let j : Fin 284612 := ⟨(284611-(a-b)).toNat,by omega⟩
  have hj : (j.val:ℤ) = 284611-(a-b) := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨false,j,⟨b.toNat,by omega⟩,⟨d.toNat,by omega⟩⟩,?_⟩
  simp only [positions,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
  omega
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
