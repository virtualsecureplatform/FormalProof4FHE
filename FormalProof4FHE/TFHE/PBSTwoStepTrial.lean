module
public import FormalProof4FHE.TFHE.PBSTwoStepShift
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

abbrev Choice := (Fin 2048 × Fin 2048) × Minor.Weight × Minor.Weight

def shift (a : Z) (u : Vector) : Vector := fun i => a * floor4 u i

def goal (a b : Z) : Mosaic.Stamp :=
  Minor.target x y a b (fun i => a * offset k r R x W i + b * offset k r R y W i)

def matchesAt (c : Choice) (u v : Vector) :=
  let a := Minor.value c.2.1
  let b := Minor.value c.2.2
  Mosaic.fits 64 (Mosaic.stamp S t r c.1.1 u R + Mosaic.put (shift a u) -
    (Mosaic.stamp S t r c.1.2 v R + Mosaic.put (-(shift b v)) + goal k r R x y W a b))

def rigid (W : SwitchMasks) :=
  locked S r R x y (children t k r R x y W) W

theorem detects {d e : Direction} (h : splitPair x y d e) (hx : active x) (hy : active y)
    (u v : Vector) (hl : rigid t k r R x y (moved W d e u v)) :
    ∃ c, matchesAt t k r R x y W c (arg k r R x W u) (arg k r R y W v) := by
  have hu := left k r R x y W h u v
  have hv := right k r R x y W h u v
  obtain ⟨i,hi⟩ := probe t k r R x W hu
  obtain ⟨j,hj⟩ := probe t k r R y W hv
  simp only [rigid,locked,children,hi,hj] at hl
  obtain ⟨a,b,he⟩ := dependent x y _ _ hx hy hl.1
  refine ⟨((i,j),a,b),?_⟩
  refine Minor.test S r R x y _ _ _ _ _ (shift (Minor.value a) (arg k r R x W u))
    (-(shift (Minor.value b) (arg k r R y W v)))
    (fun l => Minor.value a * offset k r R x W l + Minor.value b * offset k r R y W l) he hl.2 ?_
  intro l
  rw [linear k r R x W hu,linear k r R y W hv]
  simp only [shift,Pi.neg_apply,Pi.sub_apply]
  ring
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
