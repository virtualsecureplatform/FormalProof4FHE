module
public import FormalProof4FHE.TFHE.PBSInteriorTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool)

theorem address :
    risk rows t z w i j 42 ≤ 1081/2^200 := by
  have h76 := (terminal rows t z w i j 76).trans end76
  have h69 := (step rows t z w i j 69 76 (by decide) (by decide)).trans
    (add_le_add layer69 (add_le_add layer69 h76))
  have h62 := (step rows t z w i j 62 69 (by decide) (by decide)).trans
    (add_le_add layer62 (add_le_add layer62 h69))
  have h55 := (step rows t z w i j 55 62 (by decide) (by decide)).trans
    (add_le_add layer55 (add_le_add layer55 h62))
  have h48 := (step rows t z w i j 48 55 (by decide) (by decide)).trans
    (add_le_add layer48 (add_le_add layer48 h55))
  have h42 := (step rows t z w i j 42 48 (by decide) (by decide)).trans
    (add_le_add layer42 (add_le_add layer42 h48))
  exact h42.trans (by norm_num)

theorem repeated :
    risk rows t z z i i 42 ≤ 545/2^200 := by
  have h76 := (terminal rows t z z i i 76).trans end76
  have h69 := (duplicate rows t z i 69 76 (by decide) (by decide)).trans
    (add_le_add layer69 h76)
  have h62 := (duplicate rows t z i 62 69 (by decide) (by decide)).trans
    (add_le_add layer62 h69)
  have h55 := (duplicate rows t z i 55 62 (by decide) (by decide)).trans
    (add_le_add layer55 h62)
  have h48 := (duplicate rows t z i 48 55 (by decide) (by decide)).trans
    (add_le_add layer48 h55)
  have h42 := (duplicate rows t z i 42 48 (by decide) (by decide)).trans
    (add_le_add layer42 h48)
  exact h42.trans (by norm_num)
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
