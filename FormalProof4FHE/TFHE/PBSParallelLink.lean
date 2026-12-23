module
public import FormalProof4FHE.TFHE.PBSParallelTarget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)
variable (s : Z) (u : Vector) (v : Bins) (p : ℝ)

abbrev Choice := Minor.Small × Fin 2048 × Fin 2048

def scale (a : Z) (w : Vector) : Vector := fun i => a * w i

def goal (a : Z) : Mosaic.Stamp :=
  Minor.target x x a 0 (scale a (Mosaic.base S r R x))

def test (c : Choice) (u : Vector) (v : Bins) :=
  let m := Minor.twice c.1
  Mosaic.fits 64 (Mosaic.stamp S t r c.2.1 u R + Mosaic.put (scale m u) -
    (Mosaic.stamp S t r c.2.2 (representative v) R + Mosaic.put 0 + goal k r R x m))

theorem link (hx : active x) (h : multiple x y) (hr : rigid t k r R x y W)
    (hu : readout S r R x W = u) (hv : Transport.angles (readout S r R y W) = v) :
    ∃ c, test t k r R x c u v := by
  obtain ⟨i,hi⟩ := by_angle t k r R x W (congrArg Transport.angles hu)
  obtain ⟨j,hj⟩ := by_angle t k r R y W (hv.trans (Merge.bins v).symm)
  simp only [rigid,locked,children,hi,hj] at hr
  obtain ⟨l,he⟩ := Minor.repeated x y _ _ hx h hr.1
  have hq : relation x x (Double.result S t r u i R)
      (Double.result S t r (representative v) j R) (Minor.twice l) 0 :=
    fun d => by rw [he d,zero_mul,zero_mul]
  refine ⟨(l,i,j),Minor.test S r R x x _ _ W _ _ (scale (Minor.twice l) u) 0
    (scale (Minor.twice l) (Mosaic.base S r R x)) hq hr.2 ?_⟩
  intro a
  simp only [scale,Minor.change,hu,Pi.zero_apply,Pi.sub_apply]
  ring

theorem comparison (X : RingTape → Cipher) (c : Choice) :
    (𝔼 u, 𝔼 v, 𝔼 A, flag (test t k r A (X A) c u v)) ≤ 1/2^6928 :=
  Mosaic.translated _ _
    (Mosaic.vectors S t r c.2.1 (scale (Minor.twice c.1)))
    (Mosaic.bins S t r c.2.2 (fun _ => 0))
    (fun A => goal k r A (X A) (Minor.twice c.1))
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
