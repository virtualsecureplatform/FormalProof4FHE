module
public import FormalProof4FHE.TFHE.PBSBalancedCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
local notation "P" => stockLaw rows (n+1)
local notation "U" => Cone.distinct n os

theorem through42 (h : bounds n 3009 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 42 os)) ≤ (U).length * (1/2^189) :=
  check bits w 42 os rows Hybrid.budget42 (by decide : fits 3009 1343 1505 201 8 1668 77)
    h (by decide +kernel)

theorem through44 (h : bounds n 3054 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 44 os)) ≤ (U).length * (1/2^183) :=
  check bits w 44 os rows Hybrid.budget44 (by decide : fits 3054 1364 1528 195 8 1692 78)
    h (by decide +kernel)

theorem through46 (h : bounds n 3198 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 46 os)) ≤ (U).length * (1/2^164) :=
  check bits w 46 os rows Hybrid.budget46 (by decide : fits 3198 1432 1600 176 8 1768 79)
    h (by decide +kernel)

theorem through48 (h : bounds n 3326 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 48 os)) ≤ (U).length * (1/2^147) :=
  check bits w 48 os rows Hybrid.budget48 (by decide : fits 3326 1492 1664 159 8 1836 81)
    h (by decide +kernel)

theorem through55 (h : bounds n 3674 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 55 os)) ≤ (U).length * (1/2^101) :=
  check bits w 55 os rows Hybrid.budget55 (by decide : fits 3674 1656 1838 113 8 2020 85)
    h (by decide +kernel)

theorem through69 (h : bounds n 4077 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 69 os)) ≤ (U).length * (1/2^48) :=
  check bits w 69 os rows Hybrid.budget69 (by decide : fits 4077 1847 2039 60 9 2232 90)
    h (by decide +kernel)

theorem deep69 (h : bounds n 4100 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 69 os)) ≤ (U).length * (1/2^45) :=
  check bits w 69 os rows Hybrid.budget69 (by decide : fits 4100 1858 2051 57 9 2244 90)
    h (by decide +kernel)

theorem twelve69 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits w 69 os)) ≤ (U).length * (1/2^45) :=
  deep69 bits w os rows (shallow os n h (by decide))

theorem through72 (h : bounds n 4123 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 72 os)) ≤ (U).length * (1/2^41) :=
  check bits w 72 os rows Hybrid.budget72 (by decide : fits 4123 1869 2062 54 9 2256 90)
    h (by decide +kernel)

theorem twelve72 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits w 72 os)) ≤ (U).length * (1/2^41) :=
  through72 bits w os rows (shallow os n h (by decide))

theorem wide72 (h : bounds n 4130 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 72 os)) ≤ (U).length * (1/2^40) :=
  check bits w 72 os rows Hybrid.budget72 (by decide : fits 4130 1872 2066 53 9 2260 90)
    h (by decide +kernel)
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
