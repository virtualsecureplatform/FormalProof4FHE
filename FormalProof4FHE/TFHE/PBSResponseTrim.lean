module
public import FormalProof4FHE.TFHE.PBSResponseStart
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

/-- The first h terms have already been bounded by the primitive
laws. Only unweighted frame counts at 28 endpoints remain. -/
def later (h v : ℕ) := ∀ j < 28,
  (∑ i ∈ Finset.Ico h (2^(13+j)), excess rows t d i) ≤
    (2:ℝ)^(13+j) * (47/2^58) - 1/2^v

theorem trim {h v : ℕ} (hh : h ≤ 8192) (hv : running rows t d h ≤ 1/2^v)
    (hc : later rows t d h v) : checks rows t d := by
  intro j hj
  have he : h ≤ 2^(13+j) :=
    hh.trans (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.le_add_right 13 j))
  rw [running,← Finset.sum_range_add_sum_Ico _ he]
  exact (add_le_add hv (hc j hj)).trans_eq (add_sub_cancel _ _)

theorem via42 (hc : later rows t 42 3 43) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_response rows t b 42 (by decide) (by decide) Compensated.reference42 (by decide)
    (trim rows t 42 (by decide) (three42 rows t) hc) n

theorem via44 (hc : later rows t 44 3 41) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_response rows t b 44 (by decide) (by decide) Compensated.reference44 (by decide)
    (trim rows t 44 (by decide) (three44 rows t) hc) n

theorem via48 (hc : later rows t 48 2 78) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_response rows t b 48 (by decide) (by decide) Compensated.reference48 (by decide)
    (trim rows t 48 (by decide) (two48 rows t) hc) n
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
