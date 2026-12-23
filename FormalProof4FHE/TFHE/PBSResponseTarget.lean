module
public import FormalProof4FHE.TFHE.PBSResponseFiber
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (k : Fixed)

variable (c : Cipher)

def draw (W : SwitchMasks) := mask (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c W

def conditioned (u : Vector) (W : SwitchMasks) := fiber (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c u W

def target (u : Vector) := read (addr (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c (conditioned k c u 0))

theorem target_eq (h : active c) (W : SwitchMasks) :
    target k c (draw k c W) = Merge.frame t (attach k W) c := by
  rw [← read_eq]
  exact congrArg read (complete _ _ _ (realizes (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c h (draw k c W) 0))

theorem target_angles (h : active c) (u : Vector) :
    (target k c u).2 = Transport.angles u :=
  congrArg Transport.angles (realizes (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c h u 0)

theorem integrate (h : active c) (f : Frame → SwitchMasks → ℝ) :
    (𝔼 W, f (Merge.frame t (attach k W) c) W) =
      𝔼 u, 𝔼 W, f (target k c u) (conditioned k c u W) := by
  simp only [←target_eq t k c h]
  exact conditional (withRing (secret k.1) k.2.1) (keyErrors k.2.2) c h (fun u => f (target k c u))

theorem fiber_eq (h : active c) (u : Vector) (W : SwitchMasks) :
    Merge.frame t (attach k (conditioned k c u W)) c = target k c u := by
  rw [← target_eq t k c h,draw,conditioned,realizes _ _ _ h]
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
