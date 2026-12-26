module
public import FormalProof4FHE.TFHE.PBSPreciseIncident
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable {n : ℕ} (rows : RowLaws stock)

include rows in
theorem inactive : (uniform Secret).real {k | ¬ActiveKey (secret k)} ≤ 1/2^630 := by
  have hu : MeasurePreserving (fun u : Random => u.1.1) (uniform Random) (uniform Secret) := by
    rw [uniform_prod (α := Fixed),uniform_prod (α := Secret)]
    exact measurePreserving_fst.comp measurePreserving_fst
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  let μ := Triple.law rows
  have hp : HasLaw (fun u : Triple.Sample => u.1.1.1) (uniform Secret) μ :=
    (hu.comp measurePreserving_fst).hasLaw
  rw [← hp.measureReal_eq (p := fun k => ¬ActiveKey (secret k))
    ((Set.to_countable _).measurableSet)]
  exact zero_bound rows

def initial (g : ℕ) : ℝ := 1/2^630 + g * (1/2^79)
def base (os : List Op) (v : Batch (n+1)) :=
  ¬ActiveKey (secret v.1) ∨ ¬ Radius.safeInputs v os

theorem key_bound :
    (stockLaw rows (n+1)).real {w | ¬ActiveKey (secret w.1)} ≤ 1/2^630 := by
  have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
  rw [he.measureReal_eq (p := fun k => ¬ActiveKey (secret k))
    ((Set.to_countable _).measurableSet)]
  exact inactive rows

theorem base_bound (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (base (n := n) os)) ≤ initial os.length :=
  (measureReal_union_le _ _).trans (add_le_add (key_bound rows) (Radius.input_bound rows os))
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
