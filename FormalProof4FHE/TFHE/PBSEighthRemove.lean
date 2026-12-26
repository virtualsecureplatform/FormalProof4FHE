module
public import FormalProof4FHE.TFHE.PBSEighthRepeat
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

variable (cs : Fin n → Cipher) (q : Tuple n)

theorem listed_mode (hn : n ≤ 5517) (hs : ¬Sparse.small cs 922)
    (hq : q ∈ Quarter.remainder Quarter.paid cs) (hg : Quarter.grid 3 q) :
    q ∈ menu n := by
  obtain ⟨hr,hb,hh⟩ := Quarter.remaining cs q hq
  refine listed q (repeated q 3 (by decide) (support cs q hs hr hb) hg) hg ?_
  exact (hh 3 (by decide) hg).trans_le
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 3*(n-5145)+1000 ≤ 2116))

def finer := (Quarter.remainder Quarter.paid cs).filter fun q => ¬Quarter.grid 3 q

def heavy := 1/2^1000 < Quarter.price (finer cs)

theorem covered (hn : n ≤ 5517) (h : Quarter.good cs) (hb : Quarter.heavy cs) :
    Letters.event cs (menu n) ∨ Quarter.good cs ∧ heavy cs := by
  refine or_iff_not_imp_left.mpr fun he => ⟨h,?_⟩
  have hh : finer cs = Quarter.remainder Quarter.paid cs := by
    unfold finer
    apply Finset.filter_true_of_mem
    exact fun k hk hg => he ⟨k,listed_mode cs k hn h.2 hk hg,(Quarter.remaining cs k hk).1⟩
  rwa [heavy,hh]
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
