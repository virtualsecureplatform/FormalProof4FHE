module
public import FormalProof4FHE.TFHE.PBSRippleBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
open Merge (Key Frame)
open Backward (danger from_keys)
open Revisit (seed clear stopped)
variable (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => Merge.keys rows
local notation "v" => (101/100:ℚ)
local notation "o" => ((0,0) : Op)
set_option exponentiation.threshold 8192

set_option maxRecDepth 24000
variable {d g : ℕ}

theorem through5188 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5188) :
    Backward.mass μ (danger t d g) ≤ 1/2^84 := by
  have h := certificate rows t (k:=2453) (p:=1/2^84) hd hu hg (by decide +kernel)
  push_cast at h
  exact h

theorem through5227 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5227) :
    Backward.mass μ (danger t d g) ≤ 1/2^68 := by
  have h := certificate rows t (k:=2492) (p:=1/2^68) hd hu hg (by decide +kernel)
  push_cast at h
  exact h

theorem through5246 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5246) :
    Backward.mass μ (danger t d g) ≤ 1/2^60 := by
  have h := certificate rows t (k:=2511) (p:=1/2^60) hd hu hg (by decide +kernel)
  push_cast at h
  exact h
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
