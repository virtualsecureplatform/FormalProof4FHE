module
public import FormalProof4FHE.TFHE.PBSCountdownWorst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Merge (Key Frame)
open Response (attach)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
variable (k : Response.Fixed) (z : Frame)
local notation "μ" => Merge.keys rows

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

theorem early : Parity.reserve 5103 ≤ 1/2^40 := Parity.limit (by decide +kernel)

/-- The whole first block, at any strict radius in the supported range. -/
theorem block (hd : 42 ≤ d) : Response.running rows t d 5103 ≤ 1/2^40 :=
  (running rows t d hd 5103 (by decide)).trans early

theorem test (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ} (h : Mixed.witness d e)
    (he : 64 ≤ e) (hc : Response.later rows t d 5103 40) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  Response.by_response rows t b d hd hu h he
    (Response.trim rows t d (by decide) (block rows t d hd) hc) n

theorem via42 (hc : Response.later rows t 42 5103 40) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  test rows t b 42 (by decide) (by decide) Compensated.reference42 (by decide) hc n

theorem via44 (hc : Response.later rows t 44 5103 40) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  test rows t b 44 (by decide) (by decide) Compensated.reference44 (by decide) hc n

theorem via46 (hc : Response.later rows t 46 5103 40) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  test rows t b 46 (by decide) (by decide) Compensated.reference46 (by decide) hc n

theorem via48 (hc : Response.later rows t 48 5103 40) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  test rows t b 48 (by decide) (by decide) Compensated.reference48 (by decide) hc n

theorem via55 (hc : Response.later rows t 55 5103 40) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  test rows t b 55 (by decide) (by decide) Compensated.reference55 (by decide) hc n
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
