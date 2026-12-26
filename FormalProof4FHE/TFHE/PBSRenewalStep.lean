module
public import FormalProof4FHE.TFHE.PBSRenewalRotation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
open Merge (Frame Key)
variable (t : Twiddles) (z w : Frame) (i j : Bool) (d : ℕ)

def transition (a : Key) :=
  Merge.result t a (Merge.frame t a (Interior.combined t z w a))

/-- An active request with two good bootstrapped inputs. Neither
incoming state is resampled, and equality of the states is allowed. -/
def missed (a : Key) :=
  ActiveKey (secret a.1) ∧
  Aggregate.close (secret a.1) 42 (Merge.result t a z) i ∧
  Aggregate.close (secret a.1) 42 (Merge.result t a w) j ∧
  active (Interior.combined t z w a) ∧
  ¬Aggregate.close (secret a.1) d (transition t z w a) (Gate.nand.truth i j)

theorem separation (a : Key) (h : missed t z w i j d a) :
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
      rw [transition,← Merge.reconstruct]
      rw [run,nand_eq] at hg
      exact hg
    exact Or.inr ⟨h.1,Stride.of_free _ (available _ h.2.2.2.1),hw,
      Precise.rotate s t R r u v i j W d hm hw⟩
  exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hw⟩
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
