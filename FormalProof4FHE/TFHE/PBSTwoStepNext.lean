module
public import FormalProof4FHE.TFHE.PBSMinorStamp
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

def child (x : Cipher) (W : SwitchMasks) :=
  follow t (Merge.frame t (k,R,W,r) x) k R r

def children (W : SwitchMasks) := (child t k r R x W,child t k r R y W)

theorem iterate (a : Frame) :
    advanceState t (k,R,W,r) (advanceState t (k,R,W,r) a) =
      Merge.frame t (k,R,W,r) (child t k r R (follow t a k R r) W) := rfl

theorem by_angle {v : Vector} (hv : Transport.angles (readout S r R x W) = Transport.angles v) :
    ∃ i, child t k r R x W = Double.result S t r v i R := by
  let z := Merge.frame t (k,R,W,r) x
  have he : z = (z.1,Transport.angles v) := Prod.ext rfl hv
  exact ⟨z.1,(congrArg (fun w => follow t w k R r) he).trans (Merge.code_follow t k r z.1 R v)⟩

theorem stable (d : Direction) (u : Vector) (h : coeff x d = 0) :
    child t k r R x (W + move d u) = child t k r R x W := by
  have he : Merge.frame t (k,R,W+move d u,r) x = Merge.frame t (k,R,W,r) x := by
    let F := fun a : AddressData stock => (((-nearest (a.body - a.correction.tdiv 2) 5 : ℤ) : Fin 2048),
      Transport.angles (fun i => (a.mask i : Z)))
    exact congrArg F (Direct.unchanged (withRing S R) (keyErrors r) x W d u h)
  rw [child,child,he]

theorem fixed_pair : Minor.fixed x y (children t k r R x y) := by
  intro V d u hx hy
  exact Prod.ext (stable t k r R x V d u hx) (stable t k r R y V d u hy)
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
