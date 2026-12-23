module
public import FormalProof4FHE.TFHE.PBSFringeBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
open Rooted (extra)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
variable {b e g i m : ℕ}

/-- Simultaneous failure event on all NAND outputs. The same bound
holds at every weaker requested radius down to denominator 42. -/
theorem arbitrary (hl : 42 ≤ d) (hh : d ≤ 84) (h : (D).length ≤ 2539) :
    (F) os ≤ (D).length * (1/2^40) :=
  (measureReal_mono (Margin.shrink bits t hl hh os)).trans (per84 bits t rows os h)

theorem joint (hl : 42 ≤ d) (hh : d ≤ 77) (h : (D).length ≤ 2505) :
    (F) os ≤ 1/2^40 :=
  (measureReal_mono (Margin.shrink bits t hl hh os)).trans (joint77 bits t rows os h)
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
