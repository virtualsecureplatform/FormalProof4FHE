module
public import FormalProof4FHE.TFHE.PBSRevisitDanger
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

variable {d g : ℕ} (hd : 42 ≤ d) (hh : d ≤ 55)
set_option maxRecDepth 24000

def early (g : ℕ) : ℚ :=
  1/2^2075 + 63/1000 * (209/28 * (2^40 * (181/209)^(5516-(g-1)))) +
    (1/2^124 + (1/2^896 + g*(1/2^105)))

theorem early_cast (g : ℕ) :
    (early g:ℝ) = cost g + (1/2^124 + (1/2^896 + g*(1/2^105))) := by
  unfold early cost AngleCount.discount Leaf.balance Parity.charge Folded.price
  push_cast
  rfl

include hd hh

theorem through {m : ℕ} (h : g ≤ m) (hm : m ≤ 5517) :
    mass μ (danger t d g) ≤ (early m:ℝ) := by
  rw [early_cast]
  refine (bound rows t hd hh (h.trans hm)).trans (add_le_add (grows h) ?_)
  gcongr

theorem short (hg : g ≤ 4800) : mass μ (danger t d g) ≤ 1/2^92 := by
  refine (through rows t hd hh hg (by decide)).trans ?_
  have h := Rat.cast_le (K := ℝ) |>.mpr (show early 4800 ≤ 1/2^92 by decide +kernel)
  push_cast at h
  exact h

theorem medium (hg : g ≤ 5000) : mass μ (danger t d g) ≤ 1/2^68 := by
  refine (through rows t hd hh hg (by decide)).trans ?_
  have h := Rat.cast_le (K := ℝ) |>.mpr (show early 5000 ≤ 1/2^68 by decide +kernel)
  push_cast at h
  exact h

theorem long (hg : g ≤ 5100) : mass μ (danger t d g) ≤ 1/2^47 := by
  refine (through rows t hd hh hg (by decide)).trans ?_
  have h := Rat.cast_le (K := ℝ) |>.mpr (show early 5100 ≤ 1/2^47 by decide +kernel)
  push_cast at h
  exact h
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
