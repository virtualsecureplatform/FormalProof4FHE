module
public import FormalProof4FHE.TFHE.PBSSpectralShared
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
open Coupled (attempt)
open Tilt (high)
variable (q : Rate) (n : ℕ)

def γ : ℝ := (tilt q)*3200/2^32
def threshold (d : ℕ) : ℝ :=
  (tilt q) * (1/(d:ℝ) - 8190 / 2^32) -
    (stock.bkSD:ℝ)^2 * (tilt q)^2 * (Dyadic.bound n:ℝ)/2 - 1/2

def level (s : Setup stock) (d : ℕ) :=
  (tilt q) * Spectral.residual s d - (stock.bkSD:ℝ)^2 * (tilt q)^2 * (Dyadic.bound n:ℝ)/2 - 1/2

theorem separation (s : Setup stock) (d : ℕ) :
    Dyadic.charge q s - level q n s d = Dyadic.weighted q s (γ q) - threshold q n d := by
  unfold Dyadic.weighted γ threshold level Spectral.residual Spectral.cap
  ring

theorem reach (s : Setup stock) (d : ℕ) (r z v e u : ℝ)
    (h : Spectral.residual s d ≤ r + z) (hv : v ≤ (Dyadic.bound n:ℝ))
    (he : e = (tilt q)*r - (stock.bkSD:ℝ)^2 * (tilt q)^2 * v/2) (hu : u = (tilt q)*z) :
    level q n s d + 1/2 ≤ e + u := by
  unfold level
  rw [he,hu]
  linarith only [mul_le_mul_of_nonneg_left h (tilt_pos q).le,
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (stock.bkSD:ℝ)^2 * (tilt q)^2)]

variable (R : RingTape) (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (d : ℕ) (x : Tape stock)
local notation "P" => attempt s t c lut (words x)
local notation "Z" => attempt s t c lut 0

theorem two_signs (hs : Coupled.stable s c) (hh : ¬ heavy n P R) (hc : (P).clean R stock.n)
    (h : Spectral.residual s d ≤ |brValue P R x + Direct.score P R|) :
    high s t c lut (project q Z 1) (tilt q) (level q n s d) R x ∨
      high s t c lut (project q Z (-1)) (-(tilt q)) (level q n s d) R x := by
  have hv := Dyadic.bounded n (withRing s R) t c lut x hh
  rcases le_abs.mp h with h|h
  · left
    refine ⟨hc,reach q n s d _ _ _ _ _ h hv rfl ?_⟩
    rw [total_eq q _ _ _ _ _ hs,Int.cast_one,mul_one]
  right
  have hu : Spectral.residual s d ≤ -brValue P R x + -Direct.score P R := by linarith only [h]
  refine ⟨hc,reach q n s d _ _ _ _ _ hu hv ?_ ?_⟩
  · change -(tilt q) * brValue P R x - (stock.bkSD:ℝ)^2 * (-tilt q:ℝ)^2 * _ / 2 = _
    ring
  rw [total_eq q _ _ _ _ _ hs,Int.cast_neg,Int.cast_one]
  ring
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
