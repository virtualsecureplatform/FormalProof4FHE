module
public import FormalProof4FHE.TFHE.PBSSchurRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
/-- After fixing the first corner, we need only two blurred residuals.
Their sum minus the fixed residual lies in [0,306688). Pairing each
possible sum with the one 153344 larger saves the two corner triangles. -/
abbrev Location := Fin 153344 × Fin 415488

def coordinates (a : ℤ) (p : Location) : ℤ × ℤ :=
  let z := a + p.1.val
  let j := (p.2.val:ℤ)
  if j ≤ z then (j,z-j) else (j-131072,z+153344-(j-131072))

theorem locate (a b c : ℤ)
    (hb : 0 ≤ b ∧ b < 284416) (hc : 0 ≤ c ∧ c < 284416)
    (hd : 0 ≤ b+c-a ∧ b+c-a < 306688) :
    ∃ p, coordinates a p = (b,c) := by
  by_cases h : b+c-a < 153344
  · refine ⟨(⟨(b+c-a).toNat,by omega⟩,⟨b.toNat,by omega⟩),?_⟩
    simp only [coordinates]
    split <;> simp only [Prod.mk.injEq] <;> omega
  refine ⟨(⟨(b+c-a-153344).toNat,by omega⟩,⟨(b+131072).toNat,by omega⟩),?_⟩
  simp only [coordinates]
  split <;> simp only [Prod.mk.injEq] <;> omega

theorem locations : Fintype.card Location = 63712591872 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
