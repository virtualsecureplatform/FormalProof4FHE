module
public import FormalProof4FHE.TFHE.PBSApertureApply
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

/-- The pre-rotation frame determined by one phase word and one mask vector. -/
def sample (s : Setup stock) (p : Z) (u : Vector) : Frame :=
  (((-nearest (((p + changeAt s u none).val : ℤ) -
     (Polar.residue u).tdiv 2) 5:ℤ) : Fin 2048), Transport.angles u)

variable (s : Setup stock) (x : Errors stock) (c : Cipher)

theorem address (W : SwitchMasks) :
    Response.read (addr s x c W) = sample s (lowPhase s x c 0) (mask s x c W) := by
  have h := (Response.invariant _ (translation s x c) W).symm
  have he : lowPhase s x c 0 + changeAt s (mask s x c W) none =
      ((addr s x c W).body : Z) := by
    rw [h,lowPhase,sub_add_cancel]
    rfl
  rw [Response.read,sample,he,Aperture.correction]
  have hv : ((((addr s x c W).body:Z).val):ℤ) = (addr s x c W).body :=
    addr_val s x c W none
  rw [hv]
  rfl

def phase := lowPhase (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c 0

theorem target_sample (hc : active c) (u : Vector) :
    Response.target k c u = sample (secret k.1) (phase k c) u := by
  rw [Response.target,address,conditioned,realizes _ _ _ hc]
  rfl
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
