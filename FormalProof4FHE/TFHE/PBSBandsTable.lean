module
public import FormalProof4FHE.TFHE.PBSBandsInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
variable (os : List Op) {p q k K b e m u g d : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

set_option exponentiation.threshold 8192
set_option maxRecDepth 24000
theorem supply : fits 2048 2455 46 9 := by decide

theorem per82 (h : (graph n os).Nodup) (hf : Frontier.fits G 2048 2455) (hg : os.length ≤ 5196) :
    (P).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤ os.length * (1/2^40) :=
  interval bits t rows os Compensated.at82 (l := 5170) h hf supply
    (by decide +kernel) (by decide +kernel) hg

theorem per84 (h : (graph n os).Nodup) (hf : Frontier.fits G 2048 2455) (hg : os.length ≤ 5195) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ os.length * (1/2^40) :=
  interval bits t rows os Compensated.at84 (l := 5170) h hf supply
    (by decide +kernel) (by decide +kernel) hg

theorem per85 (h : (graph n os).Nodup) (hf : Frontier.fits G 2048 2455) (hg : os.length ≤ 5193) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ os.length * (1/2^40) :=
  interval bits t rows os Compensated.at85 (l := 5170) h hf supply
    (by decide +kernel) (by decide +kernel) hg

theorem per86 (h : (graph n os).Nodup) (hf : Frontier.fits G 2048 2455) (hg : os.length ≤ 5180) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ os.length * (1/2^40) :=
  interval bits t rows os Compensated.at86 (l := 5170) h hf supply
    (by decide +kernel) (by decide +kernel) hg
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
