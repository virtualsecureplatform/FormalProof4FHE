module
public import FormalProof4FHE.TFHE.PBSParallelRemainder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame advanceState)
variable (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => Merge.keys rows

open Backward (level)
variable (b : Fin 1 → Bool)

theorem chain42 (hc : later rows t 42 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Backward.budget rows t b (by decide) (by decide)
    ((risk rows t (by decide) Margin.reference42 (Backward.level42 rows t) (level42 rows t)).trans
      ((add_le_add le_rfl hc).trans (by norm_num))) g

theorem chain44 (hc : later rows t 44 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Backward.budget rows t b (by decide) (by decide)
    ((risk rows t (by decide) Margin.reference44 (Backward.level44 rows t) (level44 rows t)).trans
      ((add_le_add le_rfl hc).trans (by norm_num))) g

theorem chain48 (hc : later rows t 48 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Backward.budget rows t b (by decide) (by decide)
    ((risk rows t (by decide) Margin.reference48 (Backward.level48 rows t) (level48 rows t)).trans
      ((add_le_add le_rfl hc).trans (by norm_num))) g
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
