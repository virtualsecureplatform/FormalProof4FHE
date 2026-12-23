module
public import FormalProof4FHE.TFHE.PBSRMSCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
def logBound (u : Dyadic.Rate) : ℚ :=
  let t : ℚ := u.value
  let x := t*32/(31*2^32)
  let y := t*32/2^32
  let a := 31/32 * (x*(8/2 + 2*26) + x^2*(16384^2-8^2)/24)
  let b := 1/32 * (y*(256/2 + 2*34) + y^2*(16384^2-256^2)/24)
  let g := t*3200/2^32
  let h := a + 394*a^2/8
  let c := b + 788*a/3 + g + 394*a*g/4
  let w := c/(2*h)
  h/(1-630*h/2)*((315+w)^2+630/4) - h*w^2 + (788*g/3 + 394*g^2/8)

def gap (u : Dyadic.Rate) (n d : ℕ) : ℚ :=
  (u.value:ℚ)*(1/(d:ℚ) - 8190/2^32) -
    stock.bkSD^2*(u.value:ℚ)^2*Dyadic.bound n/2 - 1/2 - logBound u

theorem exact_log (u : Dyadic.Rate) : (logBound u:ℝ) = Dyadic.premium u (γ u) := by
  unfold logBound
  dsimp only
  push_cast
  simp only [Dyadic.premium,Tilt.cap,Tilt.scale,Dyadic.offset,Dyadic.quadratic,Dyadic.linear,
    Dyadic.α,Dyadic.β,Dyadic.maskCost,Dyadic.bodyCost,
    Dyadic.price,Dyadic.maskUnit,Dyadic.bodyUnit,Dyadic.fixedCost,γ,Dyadic.tilt,Nat.cast_ofNat]

theorem exact_gap (u : Dyadic.Rate) (n d : ℕ) : (gap u n d:ℝ) = threshold u n d - Dyadic.premium u (γ u) := by
  unfold gap threshold Dyadic.tilt
  push_cast
  rw [exact_log]
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
