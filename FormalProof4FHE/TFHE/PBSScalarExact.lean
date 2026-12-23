module
public import FormalProof4FHE.TFHE.PBSScalarProject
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

/-- This identity allows signed weights and every comparison length.
It makes no claim of independence for a shared-key evaluation. -/
theorem exact (hd : 42 ≤ d) (f : Frame → ℝ) (i : ℕ) :
    (∑ y, Response.mass rows t b d k i y * f y) =
      seed rows t b k (iterate t d k f i) := by
  induction i generalizing f with
  | zero => exact initial rows t b d k f
  | succ i ih =>
    rw [Response.mass,←Response.adjoint,offset_step,←ih]
    simp only [factor _ _ _ _ hd]

theorem correction (hd : 42 ≤ d) (i j : ℕ) :
    Response.correction rows t b d i j =
      Response.mean rows (fun a => seed rows t b a
        (iterate t d a (fun y => Response.bias t d a y j) i)) := by
  apply congrArg (Response.mean rows)
  funext a
  exact exact rows t b d a hd _ i
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
