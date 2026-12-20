module
public import FormalProof4FHE.TFHE.PBSQuarterNumbers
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

/-- Grid d is the subgroup of words whose additive order divides
2^d. It is enough to check divisibility of the canonical integer. -/
def grid (d : ℕ) (k : Tuple n) := ∀ j, 2^(16-d) ∣ (k j).val

theorem within (d : ℕ) (a : Z) : a.val / 2^(16-d) < 2^d := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
  exact a.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 16 ≤ d+(16-d)))

def index (d : ℕ) (a : Z) : Fin (2^d) := ⟨_,within d a⟩

theorem recover (d : ℕ) (a b : Z) (ha : 2^(16-d) ∣ a.val)
    (hb : 2^(16-d) ∣ b.val) (he : index d a = index d b) : a = b := by
  have hh : a.val/2^(16-d) = b.val/2^(16-d) := congrArg Fin.val he
  exact Fin.ext ((Nat.div_mul_cancel ha).symm.trans
    ((congrArg (fun j => j * 2^(16-d)) hh).trans (Nat.div_mul_cancel hb)))

def limit (d n : ℕ) := (2:ℝ)^(d*(n-5145)+1000)

def band (d : ℕ) := (Harmonic.residual (requests cs)).filter
  fun k => grid d k ∧ limit d n ≤ scale k

theorem band_card (hf : Prefix.full cs 5145) (d : ℕ) :
    (band cs d).card ≤ 2^(d*(n-5145)) := by
  rw [pow_mul]
  refine Prefix.bound cs 5145 hf _ (Finset.filter_subset _ _) (index d) ?_
  exact fun u hu v hv j => recover d _ _
    ((Finset.mem_filter.mp hu).2.1 j) ((Finset.mem_filter.mp hv).2.1 j)
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
