module
public import FormalProof4FHE.TFHE.PBSMixedTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame Key)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool)

theorem heavy :
    (Merge.keys rows).real {a | Spectral.heavy (secret a.1) a.2.1} ≤ 1/2^896 := by
  apply Gates.average _ _ (by positivity)
  exact fun k => Spectral.heavy_bound rows (secret k)

theorem complete :
    Interior.risk rows t z w i j 42 ≤ 1/2^896 + risk rows t z w i j 42 := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (heavy rows) le_rfl))
  exact fun _ h => or_iff_not_imp_left.mpr fun hg => ⟨hg,h⟩

theorem address : Interior.risk rows t z w i j 42 ≤ 1/2^236 := by
  have h := (Rat.cast_le (K := ℝ)).mpr charge.1
  push_cast at h
  exact (complete rows t z w i j).trans
    ((add_le_add le_rfl (layers rows t z w i j ready).1).trans h)

theorem repeated : Interior.risk rows t z z i i 42 ≤ 1/2^237 := by
  have h := (Rat.cast_le (K := ℝ)).mpr charge.2
  push_cast at h
  exact (complete rows t z z i i).trans
    ((add_le_add le_rfl (layers rows t z z i i ready).2).trans h)
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
