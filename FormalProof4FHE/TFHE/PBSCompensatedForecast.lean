module
public import FormalProof4FHE.TFHE.PBSCompensatedMask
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
open Tilt (Forecast maskWeight bodyWeight body_abs)
open Coupled (attempt)
open Circuit.Dyadic (readBody fixed_body)

structure Works (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (w : Forecast) : Prop where
  cost : ∀ i, 0 ≤ w.price i
  test : ∀ i u, admitted u → ∃ h, admitted h ∧ ∀ y,
    Test (attempt s t c lut y) (w.price i) h
      (fun v => Real.exp (w.term i v + u * surplus (attempt s t c lut 0).addr i v))
  zero : ∀ i, angle (attempt s t c lut 0).addr i % 2048 = 0 → ∀ v, w.term i v = 0

variable (r : Pair) (p : Trial) (z : ℤ)

def project : Forecast where
  term i v := fraction r * (Margin.project r.high p z).term i v
  price i := fraction r * Tilt.blend (exponent r.high (maskWeight p z i))
    (|(bodyWeight p z i:ℝ)| * bodyCost r.high)

def due (i : RoundIdx) :=
  fraction r * (31/32 * slope r.high (maskWeight p z i))

theorem dues (hz : |z| = 1) (i : RoundIdx) : admitted (due r p z i) := by
  have hl := slope_nonneg r.high (maskWeight p z i)
  have hu := slope_small r.high (maskWeight p z i) (Tilt.mask_le p z hz i)
  unfold due
  refine ⟨mul_nonneg (fraction_pos _).le (mul_nonneg (by norm_num) hl),?_⟩
  refine (mul_le_mul_of_nonneg_right (fraction_lt r).le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 31/32) hl)).trans ?_
  linarith only [hl,hu]

theorem scale (i : RoundIdx) (v : Stored) :
    (project r p z).term i v = (tilt r.low/6696) * (Tilt.project p z).term i v := by
  change fraction r * (Margin.project r.high p z).term i v = _
  rw [Margin.scale,←mul_assoc,← mul_div_assoc,fraction_mul]

theorem total_eq (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (hs : Coupled.stable s c) (y : Errors stock) (R : RingTape) :
    Tilt.total (attempt s t c lut y) (project r (attempt s t c lut 0) z) R stock.n =
      (tilt r.low*(z:ℝ)) * Direct.score (attempt s t c lut y) R := by
  let a := attempt s t c lut y
  let b := attempt s t c lut 0
  have he : Tilt.total a (project r b z) R stock.n =
      (tilt r.low/6696) * Tilt.total a (Tilt.project b z) R stock.n := by
    simp only [Tilt.total,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,scale,Finset.mul_sum]
  rw [he,Tilt.project_total z R s t c lut hs y]
  ring
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
