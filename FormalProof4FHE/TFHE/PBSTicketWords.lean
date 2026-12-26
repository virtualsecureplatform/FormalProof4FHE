module
public import FormalProof4FHE.TFHE.PBSTicketFind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ticket
open Triple.Dormant
open scoped ENNReal
theorem words (b : ℕ) (xs : List ℕ) :
    (uniform (Sample xs)).map (draw b xs) = massWords b xs := by
  have hm := measurable_of_countable (draw b xs)
  rw [uniform,Measure.map_smul _ hm.aemeasurable,Measure.count,Measure.sum_fintype,
    Measure.map_finset_sum hm.aemeasurable,massWords]
  simp only [Sample,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,Measure.map_dirac]
  congr 1
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  let f (i : ℕ) := Measure.dirac (BitVec.ofInt b i).toFin +
    Measure.dirac (BitVec.ofInt b (-(i:ℤ))).toFin
  refine Eq.trans ?_ ((lookup_sum xs f).trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    rfl
  simp only [Nat.cast_smul_eq_nsmul,f]
end Circuit.Ticket
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
