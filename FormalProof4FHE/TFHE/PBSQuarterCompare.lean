module
public import FormalProof4FHE.TFHE.PBSQuarterRemaining
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

def good (cs : Fin n → Cipher) := Prefix.full cs 5145 ∧ ¬ Sparse.small cs 922

theorem bound (h : Prior R) (hn : n ≤ 5517) (hg : ∀ y, P y → good (R y)) :
    |signed s x R P paid| ≤ 1/2^47 := by
  have ht : 0 ≤ totalCost := by unfold totalCost tariff;positivity
  exact (signed_le s x R P paid h ht (fun y hy =>
    covered (R y) (hg y hy).1 hn (hg y hy).2)).trans (numeric_total hn)

theorem compare (h : Prior R) (hn : n ≤ 5517) (hg : ∀ y, P y → good (R y)) :
    (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z))) ≤
      (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) +
        1/2^47 - signed s x R P (remainder paid) := by
  have he := identity s x R P paid h subset
  linarith only [he,(abs_le.mp (bound s x R P h hn hg)).1]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
