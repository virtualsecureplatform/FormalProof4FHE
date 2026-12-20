module
public import FormalProof4FHE.TFHE.PBSOpeningInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Opening
open Double Triple.Dormant Fiber Cascade
open Chronology (graph)
variable {n a b e j k d l m : ℕ} {v u : ℚ}
variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun os => Measure.real P (Set.ofPred (Tilt.failure bits t d os))

variable (os tail : List Op) (hc : Frontier.continues tail)
local notation "D" => Cone.distinct n (tail++os)
set_option maxRecDepth 24000
set_option exponentiation.threshold 8192
include hc

theorem per84 (ha : os.length ≤ 2048) (hg : (D).length ≤ 5316) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 (tail++os))) ≤
      (D).length * (1/2^40) :=
  interval bits rows t Compensated.at84 os tail (l := 5150) (k := 2576) (v := 33)
    (by decide +kernel) Bands.supply (by decide +kernel) hc ha hg

theorem per85 (ha : os.length ≤ 2048) (hg : (D).length ≤ 5315) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 (tail++os))) ≤
      (D).length * (1/2^40) :=
  interval bits rows t Compensated.at85 os tail (l := 5150) (k := 2575) (v := 33)
    (by decide +kernel) Bands.supply (by decide +kernel) hc ha hg

theorem per86 (ha : os.length ≤ 2048) (hg : (D).length ≤ 5309) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 (tail++os))) ≤
      (D).length * (1/2^40) :=
  interval bits rows t Compensated.at86 os tail (l := 5150) (k := 2569) (v := 33)
    (by decide +kernel) Bands.supply (by decide +kernel) hc ha hg

theorem joint76 (ha : os.length ≤ 1994) (hg : (D).length ≤ 5287) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 (tail++os))) ≤ 1/2^40 :=
  joint bits rows t Compensated.at76 os tail
    (b := 2395) (e := 61) (j := 9) (k := 2547) (l := 5100) (v := 31)
    (by decide +kernel) hc ha hg

theorem joint77 (ha : os.length ≤ 1994) (hg : (D).length ≤ 5286) :
    (P).real (Set.ofPred (Tilt.failure bits t 77 (tail++os))) ≤ 1/2^40 :=
  joint bits rows t Compensated.at77 os tail
    (b := 2395) (e := 61) (j := 9) (k := 2546) (l := 5100) (v := 31)
    (by decide +kernel) hc ha hg

theorem joint78 (ha : os.length ≤ 1994) (hg : (D).length ≤ 5282) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 (tail++os))) ≤ 1/2^40 :=
  joint bits rows t Compensated.at78 os tail
    (b := 2395) (e := 61) (j := 9) (k := 2542) (l := 5100) (v := 31)
    (by decide +kernel) hc ha hg
end Circuit.Opening
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
