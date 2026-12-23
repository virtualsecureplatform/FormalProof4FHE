module
public import FormalProof4FHE.TFHE.PBSEstimateBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Estimate
open Double Triple.Dormant
variable {n : ℕ}
  (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "D" => Cone.distinct n os

theorem joint76 (h : (D).length ≤ 2254) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 :=
  joint Compensated.at76 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem joint77 (h : (D).length ≤ 2253) :
    (P).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 :=
  joint Compensated.at77 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem joint78 (h : (D).length ≤ 2251) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 :=
  joint Compensated.at78 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem joint79 (h : (D).length ≤ 1974) :
    (P).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤ 1/2^40 :=
  joint Compensated.at79 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem joint80 (h : (D).length ≤ 598) :
    (P).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤ 1/2^40 :=
  joint Compensated.at80 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem twelve81 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤ (D).length * (1/2^45) :=
  shallow Compensated.at81 bits t rows os (by decide)
    (by decide : Balanced.fits 4100 1858 2051 57 9 2244 90) h (by decide) (by decide +kernel)

theorem per83 (h : (D).length ≤ 2298) :
    (P).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤ (D).length * (1/2^40) :=
  amortized Compensated.at83 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem twelve83 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤ (D).length * (1/2^44) :=
  shallow Compensated.at83 bits t rows os (by decide)
    (by decide : Balanced.fits 4100 1858 2051 57 9 2244 90) h (by decide) (by decide +kernel)

theorem per84 (h : (D).length ≤ 2297) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ (D).length * (1/2^40) :=
  amortized Compensated.at84 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem twelve84 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ (D).length * (1/2^42) :=
  shallow Compensated.at84 bits t rows os (by decide)
    (by decide : Balanced.fits 4100 1858 2051 57 9 2244 90) h (by decide) (by decide +kernel)

theorem per85 (h : (D).length ≤ 2296) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ (D).length * (1/2^40) :=
  amortized Compensated.at85 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem ancestors85 (h : Rooted.fits n 2263 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ os.length * (1/2^40) :=
  by_slice Compensated.at85 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem twelve85 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ (D).length * (1/2^41) :=
  shallow Compensated.at85 bits t rows os (by decide)
    (by decide : Balanced.fits 4100 1858 2051 57 9 2244 90) h (by decide) (by decide +kernel)

theorem per86 (h : (D).length ≤ 2285) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ (D).length * (1/2^40) :=
  amortized Compensated.at86 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem ancestors86 (h : Rooted.fits n 2251 os) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ os.length * (1/2^40) :=
  by_slice Compensated.at86 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem twelve86 (h : ∀ i, Layer.depth os i ≤ 12) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ (D).length * (1/2^40) :=
  shallow Compensated.at86 bits t rows os (by decide)
    (by decide : Balanced.fits 4100 1858 2051 57 9 2244 90) h (by decide) (by decide +kernel)
end Circuit.Estimate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
