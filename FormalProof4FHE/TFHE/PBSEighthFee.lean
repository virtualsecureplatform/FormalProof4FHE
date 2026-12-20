module
public import FormalProof4FHE.TFHE.PBSEighthPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Eighth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

def word (a : Fin 8) : Z := ⟨a.val * 8192,by omega⟩

theorem even_fee (a : Z) (ha : low a) (hn : a ≠ 0) : fee a ≤ (10/37)^3 :=
  (fee_bound _ _ (by norm_num) (Quarter.strong _ ha hn)).trans_eq (by norm_num)

theorem half_fee : fee HalfWave.half ≤ (8/39)^3 := by
  refine (fee_bound _ (39/8) (by norm_num) ?_).trans_eq (by norm_num)
  rw [Quarter.gain,HalfWave.chord]
  norm_num

theorem total : (∑ a, fee (word a)) ≤ 31/25 := by
  have hz := fee_bound (word 0) 1 zero_lt_one (Quarter.lower _)
  have h1 : fee (word 1) + fee (word 5) ≤ (8/19)^3 + (10/37)^3 :=
    odd_pair (word 1) (by unfold Quarter.low;decide +kernel) (by decide +kernel)
  have h3 : fee (word 3) + fee (word 7) ≤ (8/19)^3 + (10/37)^3 :=
    odd_pair (word 3) (by unfold Quarter.low;decide +kernel) (by decide +kernel)
  have h4 : fee (word 4) ≤ (8/39)^3 := half_fee
  have h2 := even_fee (word 2) (by unfold Quarter.low;decide +kernel) (by decide +kernel)
  have h6 := even_fee (word 6) (by unfold Quarter.low;decide +kernel) (by decide +kernel)
  have he : (∑ a, fee (word a)) = fee (word 0) + (fee (word 1) + (fee (word 2) +
      (fee (word 3) + (fee (word 4) + (fee (word 5) + (fee (word 6) + fee (word 7))))))) := by
    simp only [Fin.sum_univ_succ,Fintype.sum_unique]
    rfl
  rw [he]
  linarith only [hz,h1,h2,h3,h4,h6]
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
