module
public import FormalProof4FHE.TFHE.PBSScalarRow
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

variable (m : Inputs 1)

def start := (Polar.body t b κ m:Z) - changeAt (secret k.1) (Polar.observed b κ m) none

theorem offset (v : Vector) :
    start t b k m + changeAt (secret k.1) (Polar.observed b κ (Polar.move m v)) none =
      (Polar.body t b κ (Polar.move m v):Z) := by
  rw [start,Polar.mask_move,Polar.body_move]
  simp only [changeAt,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  abel

theorem moves (v : Vector) :
    Merge.state t b 0 κ (Polar.move m v) =
    sample (secret k.1) (start t b k m) (Polar.observed b κ m + v) := by
  rw [←Polar.mask_move,sample,offset]
  refine Prod.ext ?_ rfl
  rw [Polar.first]
  have hv : (((Polar.body t b κ (Polar.move m v):Z).val):ℤ) =
      Polar.body t b κ (Polar.move m v) :=
    addr_val (withRing (secret k.1) k.2.1) (keyErrors k.2.2)
      (Merge.initial b κ (Polar.move m v)) 0 none
  simp only [hv]

def pay (f : Frame → ℝ) (x : Inputs 1) :=
  flag (Window.live t b d 0 κ x) * f (Merge.state t b 0 κ x)

theorem live (x : Inputs 1) :
    Window.live t b d 0 κ x ↔ ActiveKey (secret k.1) ∧
      Backward.fits t d κ (Merge.state t b 0 κ x) (Merge.intended b 0) := by
  simp only [Window.live,Nat.le_zero,forall_eq]
  rfl
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
