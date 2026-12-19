module
public import FormalProof4FHE.TFHE.PBSTransportProduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {n : ℕ} (rows : RowLaws stock)
    (E : Batch n → Prop) (Q : Secret → RingTape → RowWords → Vector → Prop)

theorem resample (h : ∀ k m R r, (𝔼 W, flag (E (k,m,R,W,r))) ≤
      𝔼 u, flag (Q k R r u)) (k : Secret) (m : Inputs n) :
    (law rows).real {w | E (k,m,w)} ≤
      𝔼 u, (law rows).real {w | Q k w.1 w.2.2 u} := by
  have he (u) : (law rows).real {w | Q k w.1 w.2.2 u} =
      𝔼 R, (rowDist rows).real {r | Q k R r u} := by
    rw [law,Coupled.mean_left (dist rows) (fun R p => Q k R p.2 u)]
    exact Finset.expect_congr rfl fun R _ =>
      marginal (uniform SwitchMasks) (rowDist rows) (fun r => Q k R r u)
  simp only [he]
  rw [law,Coupled.mean_left (dist rows) (fun R p => E (k,m,R,p)),Finset.expect_comm
    (f := fun u R => (rowDist rows).real {r | Q k R r u})]
  apply Finset.expect_le_expect
  intro R _
  rw [← Coupled.mean_left _ (fun u r => Q k R r u)]
  exact compare_draw (rowDist rows) (fun p : Point => E (k,m,R,p))
    (fun p : Vector × RowWords => Q k R p.2 p.1) (h k m R)

theorem lift_stock (h : ∀ k m R r, (𝔼 W, flag (E (k,m,R,W,r))) ≤
      𝔼 u, flag (Q k R r u)) :
    (stockLaw rows n).real (Set.ofPred E) ≤
      𝔼 u, (stockLaw rows n).real {w | Q w.1 w.2.2.1 w.2.2.2.2 u} := by
  have he (u) : (stockLaw rows n).real {w | Q w.1 w.2.2.1 w.2.2.2.2 u} =
      𝔼 k, (law rows).real {w | Q k w.1 w.2.2 u} := by
    rw [stockLaw,Coupled.mean_left ((inputLaw rows n).prod (law rows)) (fun k p => Q k p.2.1 p.2.2.2 u)]
    exact Finset.expect_congr rfl fun k _ =>
      marginal (inputLaw rows n) (law rows) (fun w => Q k w.1 w.2.2 u)
  simp only [he]
  rw [stockLaw,Coupled.mean_left ((inputLaw rows n).prod (law rows)) (fun k p => E (k,p)),Finset.expect_comm
    (f := fun u k => (law rows).real {w | Q k w.1 w.2.2 u})]
  refine Finset.expect_le_expect fun k _ => ?_
  apply Gates.average _ _ (Finset.expect_nonneg fun _ _ => measureReal_nonneg)
  exact resample rows E Q h k

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
