module
public import FormalProof4FHE.TFHE.PBSQuarterLetter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


variable (cs : Fin n → Cipher) (p : ℕ) (k : Tuple n)
set_option exponentiation.threshold 18000

def basic (k : Tuple n) := ∀ j, low (k j)

def short := (Harmonic.residual (requests cs)).filter basic

def rest := (Harmonic.residual (requests cs)).filter fun k => ¬ basic k

theorem card (hf : Prefix.full cs p) :
    (short cs).card ≤ 4^(n-p) := by
  refine Prefix.bound cs p hf _ (Finset.filter_subset _ _) tag ?_
  intro u hu v hv j
  exact decode ((Finset.mem_filter.mp hu).2 j) ((Finset.mem_filter.mp hv).2 j)

theorem count (hf : Prefix.full cs 5145) (hn : n ≤ 5517) :
    (short cs).card ≤ 2^744 := by
  refine (card cs 5145 hf).trans ?_
  rw [show (4:ℕ) = 2^2 from rfl,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
