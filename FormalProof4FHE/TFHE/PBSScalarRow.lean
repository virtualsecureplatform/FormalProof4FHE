module
public import FormalProof4FHE.TFHE.PBSScalarPhase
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

/-- Average of a signed continuation against a complete row of the comparison kernel. -/
def rowValue (f : Frame → ℝ) (a : Z × Bool) :=
  𝔼 u, flag (Backward.fits t d κ (sample (secret k.1) a.1 u) a.2) *
    f (sample (secret k.1) a.1 u)

theorem accepts (hd : 42 ≤ d) (ha : ActiveKey (secret k.1))
    (hq : active (Response.query t k z)) {i : Bool} (hi : Backward.fits t d κ z i)
    (y : Frame) :
    Response.keep t d k z y ↔ Backward.fits t d κ y (Gate.nand.truth i i) := by
  constructor
  · intro h
    exact not_not.mp fun hn => h.2.2 ⟨ha,i,hi,hn⟩
  intro hf
  refine ⟨hq,⟨ha,i,hi⟩,?_⟩
  rintro ⟨_,j,hj,hf'⟩
  rw [Backward.truth t hd hj hi] at hf'
  exact hf' hf

theorem as_row (hd : 42 ≤ d) (ha : ActiveKey (secret k.1))
    (hq : active (Response.query t k z)) {i : Bool} (hi : Backward.fits t d κ z i)
    (f : Frame → ℝ) :
    (∑ y, Response.kernel t d k z y * f y) =
      rowValue t d k f (phase k (Response.query t k z), Gate.nand.truth i i) := by
  rw [apply_kernel]
  let c := Response.query t k z
  have hv := Response.integrate t k c hq (fun y _ => flag (Response.keep t d k z y) * f y)
  refine hv.trans ?_
  simp only [Fintype.expect_const,target_sample k c hq,accepts t d k z hd ha hq hi]
  rfl
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
