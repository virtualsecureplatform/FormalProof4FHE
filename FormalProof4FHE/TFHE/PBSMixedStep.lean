module
public import FormalProof4FHE.TFHE.PBSMixedRotation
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
variable (t : Twiddles) (z w : Frame) (i j : Bool) (d : ℕ)

theorem separation (a : Key) (h : Renewal.missed t z w i j d a)
    (hg : light a) :
    Interior.outside t z w i j 42 a ∨ rotated t z w i j d a := by
  let s := secret a.1
  let R := a.2.1
  let W := a.2.2.1
  let r := a.2.2.2
  let u := Tree.leaf (Merge.result t a z)
  let v := Tree.leaf (Merge.result t a w)
  by_cases hw : inWindow s t R r u v i j W
  · have hm : Aggregate.misses s t R r u v i j W d := by
      refine ⟨h.2.1,h.2.2.1,fun hg => h.2.2.2.2 ?_⟩
      rw [Renewal.transition,← Merge.reconstruct]
      rw [run,nand_eq] at hg
      exact hg
    exact Or.inr ⟨h.1,Stride.of_free _ (available _ h.2.2.2.1),hw,
      Spectral.rotate s t R r u v i j W d hm hg hw⟩
  exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hw⟩
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
