module
public import FormalProof4FHE.TFHE.PBSCompensatedStart
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
/-- A conditional exponential estimate with a correction depending on
the previous accumulator. The estimate is simultaneous in every old
state. No law of that state is required. -/
structure Test (p : Trial) (b h : ℝ) (f : Stored → ℝ) : Prop where
  cost : 0 ≤ b
  budget : ∀ i old, 0 ≤ b + h * surplus p.addr i old
  initial : f (firstAcc p.lut p.addr) ≤ 1
  fresh : ∀ i old, Fine p.addr i old →
    (𝔼 W, f (p.step i old W)) ≤ Real.exp (b + h * surplus p.addr i old)
  coarse : ∀ i old, Live p.addr i old →
    (𝔼 W, f (p.step i old W)) ≤ Real.exp (b + h * surplus p.addr i old + 1/2)

variable (p : Trial)

theorem ordinary {b : ℝ} {f : Stored → ℝ} (hf : p.Test b f) : Test p b 0 f where
  cost := hf.cost
  budget _ _ := by rw [zero_mul,add_zero]; exact hf.cost
  initial := hf.start
  fresh i u h := by rw [zero_mul,add_zero]; exact hf.fresh i u h
  coarse i u h := by rw [zero_mul,add_zero]; exact hf.coarse i u h

theorem blend {f g : Stored → ℝ} {a b h : ℝ}
    (hf : Test p a h (fun u => Real.exp (f u))) (hg : p.Test b (fun u => Real.exp (g u))) :
    Test p (Tilt.blend a b) (31/32*h)
      (fun u => Real.exp (Tilt.blend (f u) (g u))) where
  cost := by unfold Tilt.blend; linarith only [hf.cost,hg.cost]
  budget i v := by unfold Tilt.blend; linarith only [hf.budget i v,hg.cost]
  initial := by
    refine (Tilt.blend_exp _ _).trans ?_
    unfold Tilt.blend
    linarith only [hf.initial,hg.start]
  fresh i old he := by
    refine (Tilt.combine (hf.fresh i old he) (hg.fresh i old he)).trans_eq ?_
    unfold Tilt.blend
    ring_nf
  coarse i old he := by
    refine (Tilt.combine (hf.coarse i old he) (hg.coarse i old he)).trans_eq ?_
    unfold Tilt.blend
    ring_nf
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
