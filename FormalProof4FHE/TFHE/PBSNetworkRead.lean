module
public import FormalProof4FHE.TFHE.PBSNetworkAdder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
variable (b : Fin 5 → Bool) (t : Twiddles)

def decoded (v : Batch 5) (j : ℕ) :=
  decodeWord (readPhase (secret v.1) (ciphertext b t adder v j))

theorem correct_sum (v : Batch 5) (h : ¬failure b t 64 adder v) :
    number (decoded b t v) = intended b := by
  have he (j : ℕ) (hl : 5 ≤ j) (hu : j < 23) : decoded b t v j = plaintext b adder j := by
    have hh : Tilt.wordOK 64 (secret v.1) (ciphertext b t adder v j) (plaintext b adder j) :=
      not_not.mp fun hx => h ⟨j,hl,hu,hx⟩
    exact hh.1
  rw [← addition b,number,number,he 12 (by decide) (by decide),
    he 21 (by decide) (by decide),he 22 (by decide) (by decide)]

/-- One probability budget covers all 18 gate outputs, including their
word errors, as well as the decoded three-bit arithmetic result. -/
theorem sum64 (rows : RowLaws stock) :
    (stockLaw rows 5).real {v | number (decoded b t v) ≠ intended b ∨ failure b t 64 adder v} ≤
      1/2^40 := by
  refine (measureReal_mono ?_).trans (adder64 b rows t)
  exact fun v h => not_not.mp fun he => h.elim (fun h₁ => h₁ (correct_sum b t v he)) he
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
