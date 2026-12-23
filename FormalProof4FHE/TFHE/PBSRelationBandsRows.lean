module
public import FormalProof4FHE.TFHE.PBSRelationBandsArbitrary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RelationBands
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
open Quarter (scale price grid scale_pos remainder)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

def good := ¬ Greedy.short cs ∧ ¬ Sparse.small cs 922

theorem higher (h : good cs) (hn : n ≤ 5517) (hq : q ∈ unpaid cs) :
    ¬ Quarter.basic q := by
  intro hb
  have hd : Quarter.grid 2 q := by
    intro j
    rw [Quarter.coordinates _ (hb j)]
    exact dvd_mul_left _ _
  have hl : 923 ≤ (Sparse.supp q).card := lt_of_not_ge (show ¬ (Sparse.supp q).card ≤ 922
    from fun hu => h.2 ⟨_,(remaining cs q hq).1,hu⟩)
  have he : (37/10:ℝ)^923 ≤ scale q :=
    (pow_le_pow_right₀ (by norm_num) hl).trans (Quarter.dense q hb)
  exact (narrow cs q h.1 hn hq 2 (by decide) hd).not_ge ((by norm_num :
    (2:ℝ)^(2*249+999) ≤ (37/10)^923).trans he)

theorem active (h : good cs) (hn : n ≤ 5517) (hq : q ∈ unpaid cs) :
    923 ≤ (Eighth.activeSet q).card :=
  Eighth.support cs q h.2 (remaining cs q hq).1 (higher cs q h hn hq)
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
