module
public import FormalProof4FHE.TFHE.PBSStoppedPivot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
open Merge (Frame)
open Hybrid (Bits Registers)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (o : Op) (tail : List Op)
variable (y : Frame) (r : Outcome)
local notation "T" => future t d k v f o tail y

theorem cancel (ha : active (Hybrid.query f o)) (hp : pivot (Hybrid.query f o) r) :
    defect t d k v f o tail y r = 0 := by
  obtain ⟨a,hc,hq⟩ := hp
  let A := fun W => flag (T W = r)
  let B := fun W => flag (now t k f o y W)
  have he (u : Vector) :
      (𝔼 W, A W * B W) = 𝔼 W, A W * B (W + move a u) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (move a u)) _ _ fun W => ?_
    change A W * _ = A (W + move a u) * _
    have hh : A (W + move a u) = A W :=
      congrArg flag (propext (invariant_group t d k v f o tail y r W a u hc))
    rw [hh]
    rfl
  have hu (W : SwitchMasks) : (𝔼 u, B (W + move a u)) = 𝔼 V, B V :=
    shift_mean t k f o y ha a hq W
  have hg := Finset.expect_comm Finset.univ Finset.univ
    (fun u W => A W * B (W + move a u))
  simp only [←he,Fintype.expect_const,←Finset.mul_expect,hu,←Finset.expect_mul] at hg
  exact sub_eq_zero.mpr hg

theorem no_tail (ha : active (Hybrid.query f o)) (W : SwitchMasks) :
    pivot (Hybrid.query f o) (future t d k v f o [] y W) := by
  refine ⟨Response.pivot _, ?_, Response.unit _ ha⟩
  simp [covers,future,trace]
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
