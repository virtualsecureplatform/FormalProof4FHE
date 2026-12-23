module
public import FormalProof4FHE.TFHE.PBSSixteenthFour
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sixteenth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000
open Eighth (pair fee fee_bound)

def word (a : Fin 16) : Z := ⟨a.val * 4096,by omega⟩

theorem sum :
    (∑ a, fee (word a)) = (fee (word 0) +
      (fee (word 1) +
      (fee (word 2) +
      (fee (word 3) +
      (fee (word 4) +
      (fee (word 5) +
      (fee (word 6) +
      (fee (word 7) +
      (fee (word 8) +
      (fee (word 9) +
      (fee (word 10) +
      (fee (word 11) +
      (fee (word 12) +
      (fee (word 13) +
      (fee (word 14) + fee (word 15)))))))))))))))) := by
  simp only [Fin.sum_univ_succ,Fintype.sum_unique]
  rfl

theorem even : (fee (word 0) +
      (fee (word 2) +
      (fee (word 4) +
      (fee (word 6) +
      (fee (word 8) +
      (fee (word 10) +
      (fee (word 12) + fee (word 14)))))))) ≤ 31/25 := by
  have he : (∑ a, fee (Eighth.word a)) = (fee (word 0) +
        (fee (word 2) +
        (fee (word 4) +
        (fee (word 6) +
        (fee (word 8) +
        (fee (word 10) +
        (fee (word 12) + fee (word 14)))))))) := by
    simp only [Fin.sum_univ_succ,Fintype.sum_unique]
    rfl
  rw [←he]
  exact Eighth.total

theorem total : (∑ a, fee (word a)) ≤ 15/8 := by
  have h1 : (fee (word 1) + fee (word 9)) + (fee (word 5) + fee (word 13)) ≤ price :=
    four (word 1) (word 5) (by decide +kernel) (by decide +kernel)
  have h3 : (fee (word 3) + fee (word 11)) + (fee (word 7) + fee (word 15)) ≤ price :=
    four (word 3) (word 7) (by decide +kernel) (by decide +kernel)
  have he : 31/25 + 2*price ≤ 15/8 := by norm_num [price]
  rw [sum]
  linarith only [even,h1,h3,he]
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
