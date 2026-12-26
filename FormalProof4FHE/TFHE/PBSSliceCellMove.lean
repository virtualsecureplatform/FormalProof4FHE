module
public import FormalProof4FHE.TFHE.PBSSliceCellWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.SliceCell
open Double Triple.Dormant
/-- Keep the signed truncation in the numerical operation, including
crossings from a negative numerator to a positive one. -/
theorem trunc {x y : ℤ} (h : x ≤ y) :
    0 ≤ y.tdiv 2 - x.tdiv 2 ∧ y.tdiv 2 - x.tdiv 2 ≤ y-x := by
  rcases h.eq_or_lt with h|h
  · simp [h]
  have hx := Polar.truncation x
  have hy := Polar.truncation y
  omega

variable (a c : ℤ) (k : Bool)
def index (r : Low) : ℤ :=
  nearest (a+selector k*r.val - (c+r.val).tdiv 2) 5

def cell (r : Low) : Bin := ((-index a c k r : ℤ) : Bin)

/-- Orientation makes the two secret-bit cases monotone in the same
direction before reduction modulo 2048. -/
def level (r : Low) : ℤ :=
  if k then index a c k r else -index a c k r

theorem move {r t : Low} (h : r ≤ t) :
    level a c k r ≤ level a c k t ∧ level a c k t ≤ level a c k r+1 := by
  change r.val ≤ t.val at h
  have hu := trunc (show c + (r.val:ℤ) ≤ c + t.val by omega)
  cases k <;> norm_num [level,index,selector,nearest,halfStep] <;> omega

theorem same (r t : Low) :
    cell a c k r = cell a c k t ↔ level a c k r = level a c k t := by
  have hu := move a c k (show (0:Low) ≤ r from Fin.zero_le _)
  have hv := move a c k (show (0:Low) ≤ t from Fin.zero_le _)
  rw [cell,cell,Fin.ext_iff,Fin.val_intCast,Fin.val_intCast]
  cases k <;> norm_num [level] at * <;> omega
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
