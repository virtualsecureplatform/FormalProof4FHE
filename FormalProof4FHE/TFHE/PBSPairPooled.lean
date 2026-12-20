module
public import FormalProof4FHE.TFHE.PBSPairApply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
open Signed (Fingerprint marks)
open CellShift (norm2 volume sample)
open Sparse (query start)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
variable (p : Z) (R : RingTape) (a : Cipher)
set_option exponentiation.threshold 18000

def room (l : ℕ) := max l (2*l - 1614)

theorem pooled (l : ℕ) (A : Finset Sparse.Bits) (hc : A.card ≤ 2^room l) :
    (𝔼 u, flag (Sparse.observed s t r reuse p R a A u)) ≤ Sparse.rate s t r R l := by
  by_cases h : l ≤ 1614
  · rw [show room l = l from max_eq_left (by omega)] at hc
    exact Sparse.probability s t r reuse p R l a A hc
  refine probability s t r reuse p R a A (room l) l hc ?_
  unfold room
  omega
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
