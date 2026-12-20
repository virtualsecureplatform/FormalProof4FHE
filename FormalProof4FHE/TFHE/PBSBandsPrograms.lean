module
public import FormalProof4FHE.TFHE.PBSBandsCache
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

variable (tail : List Op)
local notation "D" => Cone.distinct n (tail++os)

theorem extend82 (hc : Frontier.continues tail)
    (hp : os.length ≤ 2048) (hn : (D).length ≤ 5196) :
    (P).real (Set.ofPred (Tilt.failure bits t 82 (tail++os))) ≤
      (D).length * (1/2^40) :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (per82 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)

theorem extend84 (hc : Frontier.continues tail)
    (hp : os.length ≤ 2048) (hn : (D).length ≤ 5195) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 (tail++os))) ≤
      (D).length * (1/2^40) :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (per84 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)

theorem extend85 (hc : Frontier.continues tail)
    (hp : os.length ≤ 2048) (hn : (D).length ≤ 5193) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 (tail++os))) ≤
      (D).length * (1/2^40) :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (per85 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)

theorem extend86 (hc : Frontier.continues tail)
    (hp : os.length ≤ 2048) (hn : (D).length ≤ 5180) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 (tail++os))) ≤
      (D).length * (1/2^40) :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (per86 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)

theorem extend76 (hc : Frontier.continues tail)
    (hp : os.length ≤ 2012) (hn : (D).length ≤ 5136) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 (tail++os))) ≤
      1/2^40 :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (joint76 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)

theorem extend77 (hc : Frontier.continues tail)
    (hp : os.length ≤ 2005) (hn : (D).length ≤ 5135) :
    (P).real (Set.ofPred (Tilt.failure bits t 77 (tail++os))) ≤
      1/2^40 :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (joint77 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)

theorem extend78 (hc : Frontier.continues tail)
    (hp : os.length ≤ 1994) (hn : (D).length ≤ 5127) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 (tail++os))) ≤
      1/2^40 :=
  (measureReal_mono (Profile.compact bits t (by decide) _)).trans
    (joint78 bits t rows _ (Chronology.distinct _ _) (cache _ os tail hc hp) hn)
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
