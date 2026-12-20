module
public import FormalProof4FHE.TFHE.PBSFrontierCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

theorem joint (H : Hybrid.Budget d p q) (hp : 62 ≤ p) (h : (graph n os).Nodup)
    (hf : fits G 1865 2252) (hn : os.length ≤ 5117) :
    (F) os ≤ 1/2^40 := by
  have hh := limit bits t d rows os (r := 1/2^40) H hp h hf plan55 hn
    (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem per (H : Hybrid.Budget d p q) (hp : 49 ≤ p) (hd : d ≤ 83)
    (h : (graph n os).Nodup) (hf : fits G 1912 2304) (hn : os.length ≤ 5176) :
    (F) os ≤ os.length * (1/2^40) := by
  by_cases hs : os.length ≤ 2298
  · refine (measureReal_mono (Margin.shrink bits t H.low hd os)).trans ?_
    exact (Estimate.per83 bits t rows os ((Chronology.size n os).trans hs)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))
  rw [mul_one_div]
  by_cases ht : os.length ≤ 5117
  · have hh := limit bits t d rows os (r := 590/2^40) H hp h hf plan42 ht
      (by decide) (by decide +kernel)
    push_cast at hh
    exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 590 ≤ os.length))
      (by positivity))
  have hh := limit bits t d rows os (r := 5093/2^40) H hp h hf plan42 hn
    (by decide) (by decide +kernel)
  push_cast at hh
  exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 5093 ≤ os.length))
    (by positivity))

theorem joint55 (h : (graph n os).Nodup) (hf : fits G 1865 2252) (hn : os.length ≤ 5117) :
    (P).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^40 :=
  joint bits t 55 rows os Hybrid.budget55 (by decide) h hf hn

theorem per69 (h : (graph n os).Nodup) (hf : fits G 1912 2304) (hn : os.length ≤ 5176) :
    (P).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ os.length*(1/2^40) :=
  per bits t 69 rows os Hybrid.budget69 (by decide) (by decide) h hf hn
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
