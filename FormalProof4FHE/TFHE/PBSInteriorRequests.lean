module
public import FormalProof4FHE.TFHE.PBSInteriorPrevious
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame Key)
variable (t : Twiddles) (z w : Frame) (a : Key) (i : Bool) (d l : ℕ)

/-- The two outputs use the very same ring table and row words, even
when the two state arguments are equal. -/
def combined := Native.combine .nand (Merge.result t a z) (Merge.result t a w)

def warning (t : Twiddles) (z w : Frame) (d : ℕ) (a : Key) :=
  Merge.warning a.1 a.2.1 (combined t z w a) d a.2.2

def selected (t : Twiddles) (z : Frame) (i : Bool) (d l : ℕ) (a : Key) :=
  ActiveKey (secret a.1) ∧ band i d l (secret a.1) (Merge.result t a z)

def joint (t : Twiddles) (z w y : Frame) (i : Bool) (d l : ℕ) (a : Key) :=
  selected t y i d l a ∧ warning t z w d a

variable (k : Secret) (R : RingTape) (r u : RowWords) (V : SwitchMasks)

theorem unchanged :
    Merge.result t (k,R,V,blend r u) z = Merge.result t (k,R,0,r) z :=
  candidate_blend (secret k) t R r u (.gate (.leaf 0) (.leaf 0))
    (Merge.representative z.2) z.1

theorem fixed_request :
    combined t z w (k,R,V,blend r u) = combined t z w (k,R,0,r) := by
  simp only [combined,unchanged]

theorem fixed_band :
    selected t z i d l (k,R,V,blend r u) = selected t z i d l (k,R,0,r) := by
  simp only [selected,unchanged]
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
