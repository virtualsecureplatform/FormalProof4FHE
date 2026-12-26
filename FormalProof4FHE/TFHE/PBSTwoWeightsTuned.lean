module
public import FormalProof4FHE.TFHE.PBSTwoWeightsMono
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
variable (w : Weight)
open Quarter (grid)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

/-- Chosen to reduce the number of candidates on the sixty-fourth grid. -/
def tuned : Weight := ⟨17/32,by norm_num⟩

theorem overhead (hn : n ≤ 5517) :
    (1+tuned.val)^n ≤ 2^3393 := by
  change (1+(17:ℝ)/32)^n ≤ _
  exact (pow_le_pow_right₀ (by norm_num : 1 ≤ 1+(17:ℝ)/32) hn).trans (by norm_num)

theorem narrow (h : ¬Greedy.short cs) (hn : n ≤ 5517) (hq : q ∈ unpaid tuned cs)
    (d : ℕ) (hd : d ≤ 16) (hg : Quarter.grid d q) :
    scale tuned q < 2^(d*249+3456) := by
  have ht : Greedy.gaps cs ≤ 249 := by
    unfold Greedy.gaps
    unfold Greedy.short at h
    omega
  refine ((inside tuned cs q hq).2 d hd hg).trans_le ?_
  rw [limit,pow_add,show 3456=63+3393 by decide,pow_add]
  have hb := positive_base tuned
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ ht))
    (mul_le_mul_of_nonneg_left (overhead hn) (by positivity)) (by positivity) (by positivity)
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
