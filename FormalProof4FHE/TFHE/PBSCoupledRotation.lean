module
public import FormalProof4FHE.TFHE.PBSCoupledWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

variable (q : Certificate) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock)

theorem possible_bound (hq : accepts q) (hl : FitsKey q.limits s) (ha : ActiveKey s)
    (v : Vector) :
    (𝔼 R, (rowDist rows).real {r | possible s t R r i j v q.limits.d}) ≤
      511*(2/2^q.bits + 9/2^63) := by
  let f := fun k R => Set.ofPred (extreme s t v (offsets i j s v k) q.limits.d R)
  refine le_trans (b := 𝔼 R, ∑ k, (rowDist rows).real (f k R)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => ?_
    refine le_trans ?_ (measureReal_iUnion_fintype_le (μ := rowDist rows) (fun k => f k R))
    exact measureReal_mono (fun r hr => Set.mem_iUnion.mpr hr) (measure_ne_top _ _)
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => cell_bound q s t v (offsets i j s v k) rows hq hl ha)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem selected_bound (R : RingTape) :
    (dist rows).real {p | event s t R p.2 a b i j p.1 q.limits.d} ≤
      𝔼 v, (rowDist rows).real {r | possible s t R r i j v q.limits.d} := by
  rw [← mean_left (rowDist rows) (fun v r => possible s t R r i j v q.limits.d)]
  exact compare_draw (rowDist rows)
    (fun p : Point => event s t R p.2 a b i j p.1 q.limits.d)
    (fun p : Vector × RowWords => possible s t R p.2 i j p.1 q.limits.d)
    (fun r => shift s t R r a b i j q.limits.d)

theorem rotation_bound (hq : accepts q) (hl : FitsKey q.limits s) (ha : ActiveKey s) :
    (law rows).real {p | event s t p.1 p.2.2 a b i j p.2.1 q.limits.d} ≤
      511*(2/2^q.bits + 9/2^63) := by
  rw [law,mean_left (dist rows) (fun R p => event s t R p.2 a b i j p.1 q.limits.d)]
  refine (Finset.expect_le_expect fun R _ => selected_bound q s t a b i j rows R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => possible_bound q s t i j rows hq hl ha v

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
