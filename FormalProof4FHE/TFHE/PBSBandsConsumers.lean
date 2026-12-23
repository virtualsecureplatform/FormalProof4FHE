module
public import FormalProof4FHE.TFHE.PBSBandsUnused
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

theorem consumers82 (hc : Frontier.continues tail) (hh : (graph n os).Nodup)
    (hp : os.length + (unused n os).card ≤ 2455) (hn : (tail++os).length ≤ 5196) :
    (P).real (Set.ofPred (Tilt.failure bits t 82 (tail++os))) ≤
      (tail++os).length * (1/2^40) := by
  obtain ⟨hu,hf⟩ := Frontier.extend os hc hh (profile n os (k := 2048) hp)
  exact per82 bits t rows _ hu hf hn

theorem consumers86 (hc : Frontier.continues tail) (hh : (graph n os).Nodup)
    (hp : os.length + (unused n os).card ≤ 2455) (hn : (tail++os).length ≤ 5180) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 (tail++os))) ≤
      (tail++os).length * (1/2^40) := by
  obtain ⟨hu,hf⟩ := Frontier.extend os hc hh (profile n os (k := 2048) hp)
  exact per86 bits t rows _ hu hf hn

theorem consumers76 (hc : Frontier.continues tail) (hh : (graph n os).Nodup)
    (hp : os.length + (unused n os).card ≤ 2415) (hn : (tail++os).length ≤ 5136) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 (tail++os))) ≤
      1/2^40 := by
  obtain ⟨hu,hf⟩ := Frontier.extend os hc hh (profile n os (k := 2012) hp)
  exact joint76 bits t rows _ hu hf hn

theorem consumers78 (hc : Frontier.continues tail) (hh : (graph n os).Nodup)
    (hp : os.length + (unused n os).card ≤ 2395) (hn : (tail++os).length ≤ 5127) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 (tail++os))) ≤
      1/2^40 := by
  obtain ⟨hu,hf⟩ := Frontier.extend os hc hh (profile n os (k := 1994) hp)
  exact joint78 bits t rows _ hu hf hn
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
