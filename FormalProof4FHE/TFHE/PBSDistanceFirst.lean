module
public import FormalProof4FHE.TFHE.PBSSparseLimit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Distance
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

def inactive (o : Op) (a : Hybrid.Base n) := ¬active (Hybrid.query (Hybrid.input bits a) o)

include t in
theorem first (o : Op) :
    Hybrid.mean rows (fun a => flag (inactive bits o a)) ≤ 1/2^5516 := by
  let u := Classical.arbitrary Merge.Frame
  have hs := Hybrid.inactive t bits rows [] o u u (by simp [Hybrid.computed])
  rw [← (Hybrid.distribution rows n).measureReal_eq
    (p := fun w => ¬active (Hybrid.ask t bits [] o u u w.1 w.2))
    ((Set.to_countable _).measurableSet)] at hs
  let f := fun (a : Hybrid.Base n) (_ : SwitchMasks) => inactive bits o a
  change ((Hybrid.base rows n).prod (uniform SwitchMasks)).real {w | f w.1 w.2} ≤ _ at hs
  rw [Merge.split _ _ f] at hs
  simpa only [f,Hybrid.mean,uniform_mean,Fintype.expect_const] using hs
end Circuit.Distance
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
