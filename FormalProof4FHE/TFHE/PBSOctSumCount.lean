module
public import FormalProof4FHE.TFHE.PBSOctSumProof
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OctSum
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

open Letters (ways oct letter row encode sample state valid places weights vanish total Row)

theorem exact_value (m : ℕ) (hm : m ≤ 15) (x y : Oct) : ways m x y = get m x y := by
  induction m generalizing x y with
  | zero => exact (first x y).symm
  | succ m ih =>
    rw [ways,ih (by omega),ih (by omega),ih (by omega),ih (by omega)]
    exact (steps ⟨m,hm⟩ x y).symm

theorem oct_bound : fibres oct 15 35770280 := by
  rintro ⟨x,y⟩
  exact (Letters.count _ x y).trans_le ((exact_value 15 le_rfl x y).trans_le (checked x y))

theorem bound (k : Z) (hk : ¬Quarter.low k) :
    fibres (PhaseSum.parallel (ι := Site) (letter k)) 15 (35770280^2758) := by
  rw [←Priority.sites]
  exact PhaseSum.product _ _ _ (PhaseSum.compress _ _ _ _ oct_bound (Letters.compressed k hk 15))
end Circuit.OctSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
