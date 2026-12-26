module
public import FormalProof4FHE.TFHE.PBSLeafLimits
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {p q k e a m : ℕ}

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

theorem until4379 (h : (graph n os).Nodup) (ht : tapered G 1002) (hn : os.length ≤ 4379) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ 1/2^177 := by
  have hh := check t 42 bits rows os (b := 1/2^177) Hybrid.budget42 h
    (by decide : Padded.fits 1002 200 12 8) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem until4409 (h : (graph n os).Nodup) (ht : tapered G 1002) (hn : os.length ≤ 4409) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ 1/2^171 := by
  have hh := check t 44 bits rows os (b := 1/2^171) Hybrid.budget44 h
    (by decide : Padded.fits 1002 200 12 8) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem until4583 (h : (graph n os).Nodup) (ht : tapered G 1002) (hn : os.length ≤ 4583) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ 1/2^135 := by
  have hh := check t 48 bits rows os (b := 1/2^135) Hybrid.budget48 h
    (by decide : Padded.fits 1002 200 12 8) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem until4804 (h : (graph n os).Nodup) (ht : tapered G 1002) (hn : os.length ≤ 4804) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^89 := by
  have hh := check t 55 bits rows os (b := 1/2^89) Hybrid.budget55 h
    (by decide : Padded.fits 1002 200 12 8) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem until5000 (h : (graph n os).Nodup) (ht : tapered G 1356) (hn : os.length ≤ 5000) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^57 := by
  have hh := check t 55 bits rows os (b := 1/2^57) Hybrid.budget55 h
    (by decide : Padded.fits 1356 68 0 9) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem until5116 (h : (graph n os).Nodup) (ht : tapered G 1356) (hn : os.length ≤ 5116) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤ 1/2^29 := by
  have hh := check t 72 bits rows os (b := 1/2^29) Hybrid.budget72 h
    (by decide : Padded.fits 1356 68 0 9) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
