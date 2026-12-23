module
public import FormalProof4FHE.TFHE.PBSBasinAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 18000
open Merge (Frame Key advanceState)
variable (t : Twiddles) (rows : RowLaws stock) (k : Secret)

theorem for_secret :
    (𝔼 p, (History.law rows).real {w | collide t (k,w) p}) ≤ cap := by
  have h := Coupled.avg_flag (rowDist rows)
    (fun (a : SamplePair) r => collide t (k,a.2.1,a.2.2,r) a.1) (by unfold cap;positivity)
    (for_rows t k)
  rw [← Finset.univ_product_univ,Finset.expect_product] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.expect_congr rfl
  intro p _
  rw [History.law,Coupled.mean_left (dist rows) (fun R q => collide t (k,R,q) p),
    ← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_congr rfl fun R _ => Coupled.mean_left (rowDist rows)
    (fun W r => collide t (k,R,W,r) p)

theorem mean_over_keys :
    (𝔼 p, (Merge.keys rows).real {k | collide t k p}) ≤ cap := by
  have he (p) : (Merge.keys rows).real {k | collide t k p} =
      𝔼 k, (History.law rows).real {w | collide t (k,w) p} :=
    Coupled.mean_left _ (fun k w => collide t (k,w) p)
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun k _ => for_secret t rows k
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
