module
public import FormalProof4FHE.TFHE.PBSSpectralTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
set_option exponentiation.threshold 1024
variable (rows : RowLaws stock)

theorem heavy_bound (s : Setup stock) :
    (law rows).real {w | heavy s w.1} ≤ 1/2^896 := by
  have h : HasLaw Prod.fst (uniform RingTape) (law rows) := measurePreserving_fst.hasLaw
  rw [h.measureReal_eq (p := heavy s) ((Set.to_countable _).measurableSet),uniform_mean]
  exact table (offset s)

def exception {n : ℕ} (v : Batch n) := heavy (secret v.1) v.2.2.1

/-- The table and its diagonal are shared by all calls. Charge this
exception once even for a long program. -/
theorem shared (n : ℕ) : (stockLaw rows n).real (Set.ofPred exception) ≤ 1/2^896 := by
  apply Gates.average _ _ (by positivity)
  intro k
  apply Gates.average _ _ (by positivity)
  intro _
  exact heavy_bound rows (secret k)
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
