module
public import FormalProof4FHE.TFHE.PBSSparseRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
open Signed (Fingerprint marks)
open CellShift (sample norm2 volume norm_nonneg)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
variable (p : Z) (R : RingTape)
set_option exponentiation.threshold 18000

theorem envelope_pos (m : ℕ) : 0 ≤ envelope s t r R m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => positive _ _ _ _ _ _ _

/-- Averaging only the common ring tape. All phases and both reuse
choices were accounted for inside the same nonnegative sum. -/
theorem average {m h : ℕ} (hc : m + 2*h ≤ 2690) :
    (𝔼 R, rate s t r R m) ≤ 1/2^h := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (Smooth.square (fun R => rate s t r R m)).trans ?_
  simp only [rate,Real.sq_sqrt (envelope_pos s t r _ m)]
  refine (envelope_le s t r m).trans ?_
  rw [div_pow,one_pow,←pow_mul,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
