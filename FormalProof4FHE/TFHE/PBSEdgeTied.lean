module
public import FormalProof4FHE.TFHE.PBSEdgeRequest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
open Merge (Key)
variable (t : Twiddles) (b : Fin 1 → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows 1
local notation "μ" => Merge.keys rows

theorem conditional (k : Key) :
    ((ν).prod ν).real {p | tied t b (k,p)} ≤
      𝔼 p, flag (exceptionalPair t k p) := by
  have hl := (Coincide.law_source b k rows).prod (Coincide.law_source b k rows)
  rw [← uniform_mean,uniform_prod,← hl.hasLaw.measureReal_eq (p := exceptionalPair t k)
    ((Set.to_countable _).measurableSet)]
  exact measureReal_mono fun p hp => taken t b k p.1 p.2 hp

theorem linked :
    ((μ).prod ((ν).prod ν)).real (Set.ofPred (tied t b)) ≤ 2/2^6930 + 1/2^7245 := by
  refine le_trans ?_ (average t rows)
  change ((μ).prod ((ν).prod ν)).real {w | tied t b (w.1,w.2)} ≤ _
  rw [Merge.split μ ((ν).prod ν) (fun k p => tied t b (k,p)),Merge.exchange _ (exceptionalPair t)]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (conditional t b rows k) measureReal_nonneg
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
