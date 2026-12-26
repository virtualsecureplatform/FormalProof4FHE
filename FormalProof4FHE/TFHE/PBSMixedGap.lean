module
public import FormalProof4FHE.TFHE.PBSMixedRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
def logBound (u : Dyadic.Rate) (p : ℚ) : ℚ :=
  let t : ℚ := u.value
  let x := t*32/(31*2^32)
  let y := t*32/2^32
  let a := 31/32 * (x*(8/2 + 2*26) + x^2*(16384^2-8^2)/24)
  let b := 1/32 * (y*(256/2 + 2*34) + y^2*(16384^2-256^2)/24)
  let r : ℚ := 5/64
  let g := t*3200/2^32 + r
  let h := a + 394*a^2/8
  let c := b + 788*a/3 + g + 394*a*g/4 + (p-r)
  let w := c/(2*h)
  h/(1-630*h/2)*((315+w)^2+630/4) - h*w^2 + (788*g/3 + 394*g^2/8 - p*315 - r*(788/3))

def gap (q : Dyadic.Rate) (n d l : ℕ) (p : ℚ) : ℚ :=
  (q.value:ℚ)*(1/(l:ℚ) - 8190/2^32) -
    stock.bkSD^2*(q.value:ℚ)^2*Dyadic.bound n/2 - 1/2 - logBound q p +
    (2560*(1/8 - (16+1/2)/65536 - 2/d) - addressProxy stock * 2560^2/2 -
    (316*5/256 + 788/3*5/64 + 630*(1624/100000)))

theorem exact_log (u : Dyadic.Rate) (p : ℚ) :
    (logBound u p:ℝ) = premium u (RMS.γ u) p (5/64) := by
  unfold logBound
  dsimp only
  push_cast
  simp only [premium,offset,slope,constantPart,Tilt.cap,Tilt.scale,Dyadic.quadratic,Dyadic.linear,
    Dyadic.α,Dyadic.β,Dyadic.maskCost,Dyadic.bodyCost,Dyadic.price,Dyadic.maskUnit,
    Dyadic.bodyUnit,Dyadic.fixedCost,RMS.γ,Dyadic.tilt,Nat.cast_ofNat]

theorem exact_gap (q : Dyadic.Rate) (n d l : ℕ) (p : ℚ) :
    (gap q n d l p : ℝ) =
      -(premium q (RMS.γ q) p (5/64) + (Address.base d - RMS.threshold q n l)) := by
  unfold gap
  push_cast
  rw [exact_log]
  unfold Address.base Address.level Address.charge RMS.threshold Dyadic.tilt
  ring
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
