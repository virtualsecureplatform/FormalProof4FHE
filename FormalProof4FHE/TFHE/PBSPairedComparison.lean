module
public import FormalProof4FHE.TFHE.PBSPairedDiagonal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Frame Key)
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  (rows : RowLaws stock) (ν : Measure X) [IsProbabilityMeasure ν]
  (t : Twiddles) (i j : Bool) (d : ℕ)
  (P : Key → X → Prop) (q : Dyadic.Rate) (n : ℕ) (a : ℝ)
local notation "μ" => Merge.keys rows

theorem compare_pair (f : Key → X → Frame × Frame) (hn : n ≤ 1003) :
    2*a * ((μ).prod ν).real {w | P w.1 w.2 ∧ reject t i j d (f w.1 w.2) w.1} ≤
      Merge.moment μ ν P f + a^2 * bill d q n :=
  (Merge.comparison μ ν P f (fun k p => reject t i j d p k) a).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pair rows t i j d q n hn) (sq_nonneg a)))

theorem compare_self (f : Key → X → Frame) (hn : n ≤ 1003) :
    2*a * ((μ).prod ν).real
      {w | P w.1 w.2 ∧ reject t i i d (f w.1 w.2,f w.1 w.2) w.1} ≤
      Merge.moment μ ν P f + a^2 * bill d q n :=
  (Merge.comparison μ ν P f (fun k z => reject t i i d (z,z) k) a).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (diagonal rows t i d q n hn) (sq_nonneg a)))
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
