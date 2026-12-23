module
public import FormalProof4FHE.TFHE.PBSResponseUpper
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
set_option exponentiation.threshold 8192
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

def within (s : ℕ) :=
  ∀ n, 5117 ≤ n → n+1 < 2^40 → shared rows t b d n ≤ n * (1/2^40 - 1/2^s)

theorem all (hd : 42 ≤ d) (hu : d ≤ 55) {e s : ℕ} (h : Mixed.witness d e)
    (hv : limit e ≤ 1/2^s) (hc : within rows t b d s) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) := by
  by_cases hm : 2^40 ≤ n+1
  · exact Renewal.saturation rows t b n hm
  by_cases hl : n ≤ 5116
  · refine (Window.early rows t b hd (by omega) hl).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
  exact suffices_at rows t b d hd hu h hv (hc _ (by omega) (by omega))

theorem chain42 (hc : within rows t b 42 200) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  all rows t b 42 (by decide) (by decide) Compensated.reference42
    (by norm_num [limit]) hc n

theorem chain44 (hc : within rows t b 44 194) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  all rows t b 44 (by decide) (by decide) Compensated.reference44
    (by norm_num [limit]) hc n

theorem chain46 (hc : within rows t b 46 175) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  all rows t b 46 (by decide) (by decide) Compensated.reference46
    (by norm_num [limit]) hc n

theorem chain48 (hc : within rows t b 48 158) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  all rows t b 48 (by decide) (by decide) Compensated.reference48
    (by norm_num [limit]) hc n

theorem chain55 (hc : within rows t b 55 112) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  all rows t b 55 (by decide) (by decide) Compensated.reference55
    (by norm_num [limit]) hc n
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
