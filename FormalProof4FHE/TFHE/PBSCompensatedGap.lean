module
public import FormalProof4FHE.TFHE.PBSCompensatedCell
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
open RMS (γ threshold)
def logBound (u : Pair) : ℚ :=
  let t : ℚ := u.high.value
  let l : ℚ := u.low.value
  let x := t*32/(31*2^32)
  let y := t*32/2^32
  let a := l/t * (31/32 * (x*(8/2 + 2*(2*(119/40+2113200/931000))) +
    x^2*(16384^2-8^2)/24 + 1/2^50))
  let b := l/t * (1/32 * (y*(256/2 + 2*34) + y^2*(16384^2-256^2)/24))
  let g := l*3200/2^32
  let h := a + 394*a^2/8
  let c := b + 788*a/3 + g + 394*a*g/4
  let w := c/(2*h)
  h/(1-630*h/2)*((315+w)^2+630/4) - h*w^2 + (788*g/3 + 394*g^2/8)

def gap (u : Pair) (n d : ℕ) : ℚ :=
  (u.low.value:ℚ)*(1/(d:ℚ) - 8190/2^32) -
    stock.bkSD^2*(u.low.value:ℚ)^2*Dyadic.bound n/2 - 1/2 - logBound u

theorem exact_log (u : Pair) : (logBound u:ℝ) = premium u (γ u.low) := by
  unfold logBound
  dsimp only
  push_cast
  simp only [premium,Tilt.cap,Tilt.scale,offset,quadratic,linear,
    α,β,maskCost,unitCost,allowance,centerEnergy,fraction,Dyadic.bodyCost,
    Dyadic.price,Dyadic.maskUnit,Dyadic.bodyUnit,fixedCost,RMS.γ,Dyadic.tilt,Nat.cast_ofNat]

theorem exact_gap (u : Pair) (n d : ℕ) : (gap u n d:ℝ) =
    threshold u.low n d - premium u (γ u.low) := by
  unfold gap RMS.threshold Dyadic.tilt
  push_cast
  rw [exact_log]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
