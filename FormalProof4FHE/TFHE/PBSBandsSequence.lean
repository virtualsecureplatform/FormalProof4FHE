module
public import FormalProof4FHE.TFHE.PBSBandsJoint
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

open Frontier (continues extend small)
variable (tail : List Op)

theorem suffix82 (hc : continues tail) (hh : (graph n os).Nodup)
    (hp : os.length ≤ 2048) (hn : (tail++os).length ≤ 5196) :
    (P).real (Set.ofPred (Tilt.failure bits t 82 (tail++os))) ≤
      (tail++os).length * (1/2^40) := by
  obtain ⟨hu,hf⟩ := extend os hc hh (small os (b := 2455) hp)
  exact per82 bits t rows _ hu hf hn

theorem suffix86 (hc : continues tail) (hh : (graph n os).Nodup)
    (hp : os.length ≤ 2048) (hn : (tail++os).length ≤ 5180) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 (tail++os))) ≤
      (tail++os).length * (1/2^40) := by
  obtain ⟨hu,hf⟩ := extend os hc hh (small os (b := 2455) hp)
  exact per86 bits t rows _ hu hf hn

theorem suffix76 (hc : continues tail) (hh : (graph n os).Nodup)
    (hp : os.length ≤ 2012) (hn : (tail++os).length ≤ 5136) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 (tail++os))) ≤
      1/2^40 := by
  obtain ⟨hu,hf⟩ := extend os hc hh (small os (b := 2415) hp)
  exact joint76 bits t rows _ hu hf hn

theorem suffix78 (hc : continues tail) (hh : (graph n os).Nodup)
    (hp : os.length ≤ 1994) (hn : (tail++os).length ≤ 5127) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 (tail++os))) ≤
      1/2^40 := by
  obtain ⟨hu,hf⟩ := extend os hc hh (small os (b := 2395) hp)
  exact joint78 bits t rows _ hu hf hn
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
