module
public import FormalProof4FHE.TFHE.PBSRelationBandsTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RelationBands
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

private theorem assemble {a b c d e f : ℝ} (he : a-b = c+d)
    (hv : -(630 * (17 * e * f)) ≤ c)
    (hu : -(630 * (e * f)) ≤ d)
    (hn : 630 * (18 * e * f) ≤ 1/2^47) : b ≤ a + 1/2^47 := by
  linarith only [he,hv,hu,hn]

theorem compare (h : Prior R) (hb : ∀ y, P y → ¬heavy (R y)) :
    (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z))) ≤
      (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) + 1/2^47 := by
  have ht : 0 ≤ threshold n := by unfold threshold;positivity
  have he := Quarter.identity s x R P paid h subset
  have hv := abs_le.mp (Quarter.signed_le s x R P paid h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) ht) (fun _ _ => paid_le _))
  have hu := abs_le.mp (Quarter.signed_le s x R P (Quarter.remainder paid) h ht
    (fun y hy => le_of_not_gt (hb y hy)))
  exact assemble he hv.1 hu.1 (numeric n)
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
