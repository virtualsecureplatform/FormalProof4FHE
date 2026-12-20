module
public import FormalProof4FHE.TFHE.PBSMinorParallel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber
open Mosaic (base around near)
variable (s : Setup stock) (r : RowWords) (R : RingTape)
variable (x y z w : Cipher) (W : SwitchMasks)

def readout := mask (withRing s R) (keyErrors r) x W

def change := readout s r R x W - base s r R x

theorem readout_add (d : Direction) (u : Vector) (i : RoundIdx) :
    readout s r R x (W + move d u) i = readout s r R x W i + coeff x d * u i :=
  delta _ _ x W d u (some i)

theorem change_add (d : Direction) (u : Vector) (i : RoundIdx) :
    change s r R x (W + move d u) i = change s r R x W i + coeff x d * u i := by
  simp only [change,Pi.sub_apply,readout_add]
  ring

theorem initial : change s r R x 0 = 0 := sub_self _

theorem scale {a : Z} (h : ∀ v, coeff y v = a * coeff x v) (i : RoundIdx) :
    change s r R y W i = a * change s r R x W i := by
  let f := fun U => change s r R y U i - a * change s r R x U i
  have he : ∀ U d u, f (U + move d u) = f U := by
    intro U d u
    simp only [f,change_add,h]
    ring
  have hv := Response.invariant f he W
  simp only [f,initial,Pi.zero_apply,mul_zero,sub_zero] at hv
  exact sub_eq_zero.mp hv

theorem combine {a b : Z} (h : relation x y z w a b) (i : RoundIdx) :
    2 * (change s r R z W i - change s r R w W i) =
      a * change s r R x W i + b * change s r R y W i := by
  let f := fun U => 2 * (change s r R z U i - change s r R w U i) -
    (a * change s r R x U i + b * change s r R y U i)
  have he : ∀ U d u, f (U + move d u) = f U := by
    intro U d u
    simp only [f,change_add]
    linear_combination u i * h d
  have hv := Response.invariant f he W
  simp only [f,initial,Pi.zero_apply,mul_zero,sub_zero,add_zero] at hv
  exact sub_eq_zero.mp hv
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
