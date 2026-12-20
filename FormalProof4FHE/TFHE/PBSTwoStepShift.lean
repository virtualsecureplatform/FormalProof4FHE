module
public import FormalProof4FHE.TFHE.PBSTwoStepNext
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoStep
open Double Triple.Dormant Fiber Minor
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k

def step (u : Vector) : Vector := fun i => 2 * coarse u i

def moved (d e : Direction) (u v : Vector) :=
  W + move d (step u) + move e (step v)

def arg (u : Vector) := floor4 (readout S r R x W) + u
def offset := floor4 (readout S r R x W) - Minor.change S r R x W

theorem left {d e : Direction} (h : splitPair x y d e) (u v : Vector) :
    readout S r R x (moved W d e u v) = readout S r R x W + floor4 u := by
  funext i
  rw [moved,readout_add,readout_add,h.2.2.1,h.2.2.2.2.1,zero_mul,add_zero,
    step,←mul_assoc,show (2:Z)*2=4 by decide]
  rfl

theorem right {d e : Direction} (h : splitPair x y d e) (u v : Vector) :
    readout S r R y (moved W d e u v) = readout S r R y W + floor4 v := by
  funext i
  rw [moved,readout_add,readout_add,h.2.2.2.1,h.2.2.2.2.2,zero_mul,add_zero,
    step,←mul_assoc,show (2:Z)*2=4 by decide]
  rfl

theorem probe {V : SwitchMasks} {u : Vector}
    (h : readout S r R x V = readout S r R x W + floor4 u) :
    ∃ i, child t k r R x V = Double.result S t r (arg k r R x W u) i R :=
  by_angle t k r R x V (by rw [h];exact Transport.bin_eq (Stride.aligned _ _))

theorem linear {V : SwitchMasks} {u : Vector}
    (h : readout S r R x V = readout S r R x W + floor4 u) :
    Minor.change S r R x V = floor4 (arg k r R x W u) - offset k r R x W := by
  rw [arg,CellShift.split_mask,offset,Minor.change,Minor.change,h]
  abel
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
