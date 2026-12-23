module
public import FormalProof4FHE.TFHE.PBSPaddedDepth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)
open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {g e a m p q : ℕ}

theorem depth_bound {h u : ℕ} (hd : ∀ i, Layer.depth os i ≤ h)
    (H : Hybrid.Budget d p q) (hc : fits g e a m) (hn : 2^h-1 ≤ g)
    (hu : (g:ℚ)*(1/2^e+1/2^p) ≤ 1/2^u) :
    F ≤ os.length * (1/2^u) :=
  each t d bits rows os H hc (fun xs o ys he => (covers n os hd xs o ys he).trans hn) hu

theorem ten42 (hd : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      os.length * (1/2^178) :=
  depth_bound t 42 bits rows os hd Hybrid.budget42
    (by decide : fits 1023 189 11 8) (by decide) (by decide +kernel)

theorem ten44 (hd : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      os.length * (1/2^173) :=
  depth_bound t 44 bits rows os hd Hybrid.budget44
    (by decide : fits 1023 184 11 8) (by decide) (by decide +kernel)

theorem ten48 (hd : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^137) :=
  depth_bound t 48 bits rows os hd Hybrid.budget48
    (by decide : fits 1023 148 8 8) (by decide) (by decide +kernel)

theorem ten55 (hd : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      os.length * (1/2^91) :=
  depth_bound t 55 bits rows os hd Hybrid.budget55
    (by decide : fits 1023 102 4 8) (by decide) (by decide +kernel)

theorem ten69 (hd : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      os.length * (1/2^39) :=
  depth_bound t 69 bits rows os hd Hybrid.budget69
    (by decide : fits 1023 69 1 9) (by decide) (by decide +kernel)

theorem ten72 (hd : ∀ i, Layer.depth os i ≤ 10) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^32) :=
  depth_bound t 72 bits rows os hd Hybrid.budget72
    (by decide : fits 1023 68 0 9) (by decide) (by decide +kernel)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
