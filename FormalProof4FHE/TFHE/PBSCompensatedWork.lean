module
public import FormalProof4FHE.TFHE.PBSCompensatedForecast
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
open Tilt (Forecast maskWeight bodyWeight)
open Coupled (attempt)
open Circuit.Dyadic (readBody fixed_body)
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
local notation "q₀" => attempt s t c lut 0

theorem fixed_surplus (hs : Coupled.stable s c) (y : Errors stock) (i : RoundIdx)
    (v : Stored) :
    surplus (attempt s t c lut y).addr i v = surplus (q₀).addr i v := by
  have ha : (attempt s t c lut y).addr.mask = (q₀).addr.mask := hs y
  simp only [surplus,digitSize,Margin.size,digits,difference,ha]

theorem works (r : Pair) (z : ℤ) (hs : Coupled.stable s c)
    (ha : ActiveKey s) (hz : |z| = 1) :
    Works s t c lut (project r q₀ z) where
  cost i := by
    have hx := nonnegative r.high (maskWeight q₀ z i)
    have hb := body_positive r.high
    have hf := fraction_pos r
    simp only [project,Tilt.blend]
    positivity
  test i u hu := by
    refine ⟨due r q₀ z i,dues r q₀ z hz i,fun y => ?_⟩
    have hf := fixed_test r.high s t c lut hs _ (Tilt.mask_le q₀ z hz) i y
    have hb := fixed_body r.high s t c lut hs ha _
      (Tilt.body_le q₀ z hz i) (position ((q₀).pos i)) i y
    have he := corrected r _ ha i hu (blend _ hf hb)
    simp only [fixed_surplus s t c lut hs] at he
    exact he
  zero i h v := by
    rw [scale,(Tilt.works z s t c lut hs ha hz).zero i h,mul_zero]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
