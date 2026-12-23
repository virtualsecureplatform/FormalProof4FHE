module
public import FormalProof4FHE.TFHE.PBSExpansionCache
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
variable {p q k g m e : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits w d ps)
local notation "G" => List.toFinset (Chronology.graph n os)

local notation "D" => Cone.distinct n os

set_option maxRecDepth 20000
set_option exponentiation.threshold 8192

theorem through42 (h : covers n 1242 4388 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 42 os)) ≤ (D).length * (1/2^189) :=
  compressed bits w 42 os rows Hybrid.budget42 (by decide : FanIn.fits 1242 201 8)
    h (by decide) (by decide +kernel)

theorem eleven42 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 42 os)) ≤ (D).length * (1/2^189) :=
  through42 bits w os rows (shallow os n h (by decide) (by decide))

theorem through44 (h : covers n 1259 4416 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 44 os)) ≤ (D).length * (1/2^183) :=
  compressed bits w 44 os rows Hybrid.budget44 (by decide : FanIn.fits 1259 195 9)
    h (by decide) (by decide +kernel)

theorem eleven44 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 44 os)) ≤ (D).length * (1/2^183) :=
  through44 bits w os rows (shallow os n h (by decide) (by decide))

theorem through46 (h : covers n 1310 4508 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 46 os)) ≤ (D).length * (1/2^164) :=
  compressed bits w 46 os rows Hybrid.budget46 (by decide : FanIn.fits 1310 176 9)
    h (by decide) (by decide +kernel)

theorem eleven46 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 46 os)) ≤ (D).length * (1/2^164) :=
  through46 bits w os rows (shallow os n h (by decide) (by decide))

theorem through48 (h : covers n 1356 4589 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 48 os)) ≤ (D).length * (1/2^147) :=
  compressed bits w 48 os rows Hybrid.budget48 (by decide : FanIn.fits 1356 159 9)
    h (by decide) (by decide +kernel)

theorem eleven48 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 48 os)) ≤ (D).length * (1/2^147) :=
  through48 bits w os rows (shallow os n h (by decide) (by decide))

theorem through55 (h : covers n 1480 4809 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 55 os)) ≤ (D).length * (1/2^101) :=
  compressed bits w 55 os rows Hybrid.budget55 (by decide : FanIn.fits 1480 113 9)
    h (by decide) (by decide +kernel)

theorem eleven55 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 55 os)) ≤ (D).length * (1/2^101) :=
  through55 bits w os rows (shallow os n h (by decide) (by decide))

theorem through69 (h : covers n 1624 5063 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 69 os)) ≤ (D).length * (1/2^48) :=
  compressed bits w 69 os rows Hybrid.budget69 (by decide : FanIn.fits 1624 60 10)
    h (by decide) (by decide +kernel)

theorem eleven69 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 69 os)) ≤ (D).length * (1/2^48) :=
  through69 bits w os rows (shallow os n h (by decide) (by decide))

theorem through72 (h : covers n 1646 5110 os) :
    (P).real (Set.ofPred (Tilt.failure bits w 72 os)) ≤ (D).length * (1/2^40) :=
  compressed bits w 72 os rows Hybrid.budget72 (by decide : FanIn.fits 1646 52 10)
    h (by decide) (by decide +kernel)

theorem eleven72 (h : ∀ i, Layer.depth os i ≤ 11) :
    (P).real (Set.ofPred (Tilt.failure bits w 72 os)) ≤ (D).length * (1/2^40) :=
  through72 bits w os rows (shallow os n h (by decide) (by decide))
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
