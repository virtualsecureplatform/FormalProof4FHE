module
public import FormalProof4FHE.TFHE.PBSAddressObserve
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)
    (rows : RowLaws stock)

def score (w : Batch (n+1) × Test) := observe bits t os o w.1 w.2

/-- The request in the reference measure can depend on the entire
original experiment, even on entries selected by the same gate. -/
theorem reference (d : ℕ) :
    ((stockLaw rows (n+1)).prod (testLaw rows)).real {w | alert d (score bits t os o w)} ≤
      bill d := by
  let μ := (inputLaw rows (n+1)).prod (law rows)
  let P := fun (k : Secret) (u : (Inputs (n+1) × Sample) × Test) =>
    alert d (observe bits t os o (k,u.1) u.2)
  have hp := measurePreserving_prodAssoc (uniform Secret) μ (testLaw rows)
  change (((uniform Secret).prod μ).prod (testLaw rows)).real
    {x | P (MeasurableEquiv.prodAssoc x).1 (MeasurableEquiv.prodAssoc x).2} ≤ _
  rw [hp.hasLaw.measureReal_eq (p := fun y => P y.1 y.2) ((Set.to_countable _).measurableSet)]
  rw [Coupled.mean_left (μ.prod (testLaw rows)) P]
  refine le_trans ?_ (average d)
  refine Finset.expect_le_expect fun k _ => ?_
  apply Gates.average μ (testLaw rows) (price_nonneg d k)
  exact fun x => test_bound rows t k x.2.1 (request bits t os o (k,x)) x.2.2.1 d
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
