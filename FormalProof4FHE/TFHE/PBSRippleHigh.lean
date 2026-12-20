module
public import FormalProof4FHE.TFHE.PBSRippleLow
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

theorem through5256 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5256) :
    Backward.mass μ (danger t d g) ≤ 1/2^56 := by
  have h := certificate rows t (k:=2521) (p:=1/2^56) hd hu hg (by decide +kernel)
  push_cast at h
  exact h

theorem through5272 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5272) :
    Backward.mass μ (danger t d g) ≤ 1/2^49 := by
  have h := certificate rows t (k:=2537) (p:=1/2^49) hd hu hg (by decide +kernel)
  push_cast at h
  exact h

theorem through5294 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5294) :
    Backward.mass μ (danger t d g) ≤ 1/2^40 := by
  have h := certificate rows t (k:=2559) (p:=1/2^40) hd hu hg (by decide +kernel)
  push_cast at h
  exact h

theorem through5323 (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5323) :
    Backward.mass μ (danger t d g) ≤ 1/2^28 := by
  have h := certificate rows t (k:=2588) (p:=1/2^28) hd hu hg (by decide +kernel)
  push_cast at h
  exact h
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
