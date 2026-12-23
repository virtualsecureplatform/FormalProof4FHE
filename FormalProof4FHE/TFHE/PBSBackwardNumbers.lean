module
public import FormalProof4FHE.TFHE.PBSBackwardLate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem later42 (hc : late rows t 42 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  budget rows t b (by decide) (by decide)
    ((shifted rows t (by decide) Margin.reference42 (level42 rows t)).trans
      ((add_le_add le_rfl hc).trans (by norm_num))) g

theorem later44 (hc : late rows t 44 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  budget rows t b (by decide) (by decide)
    ((shifted rows t (by decide) Margin.reference44 (level44 rows t)).trans
      ((add_le_add le_rfl hc).trans (by norm_num))) g

theorem later48 (hc : late rows t 48 ≤ 11/2^55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  budget rows t b (by decide) (by decide)
    ((shifted rows t (by decide) Margin.reference48 (level48 rows t)).trans
      ((add_le_add le_rfl hc).trans (by norm_num))) g
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
