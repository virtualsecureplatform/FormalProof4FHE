module
public import FormalProof4FHE.TFHE.PBSPreciseTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Coupled (attempt)
open Tilt (high project_total)

def γ : ℝ := 6696*stock.n*13/2^32
def threshold (d : ℕ) : ℝ :=
  6696 * (1/(d:ℝ) - stock.n * (13:ℝ) / 2^32) -
    (stock.bkSD:ℝ)^2 * 6696^2 * (Fine.bound:ℝ)/2 - 1/2

def level (s : Setup stock) (d : ℕ) :=
  6696 * residual s d - (stock.bkSD:ℝ)^2 * 6696^2 * (Fine.bound:ℝ)/2 - 1/2

theorem separation (s : Setup stock) (d : ℕ) :
    charge s - level s d = weighted s γ - threshold d := by
  unfold weighted γ threshold level residual units
  push_cast
  ring

theorem reach (s : Setup stock) (d : ℕ) (r z v e u : ℝ)
    (h : residual s d ≤ r + z) (hv : v ≤ (Fine.bound:ℝ))
    (he : e = 6696*r - (stock.bkSD:ℝ)^2 * 6696^2 * v/2) (hu : u = 6696*z) :
    level s d + 1/2 ≤ e + u := by
  unfold level
  rw [he,hu]
  linarith only [h,mul_le_mul_of_nonneg_left hv (sq_nonneg (stock.bkSD:ℝ))]

variable (R : RingTape) (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (d : ℕ) (x : Tape stock)
local notation "P" => attempt s t c lut (words x)
local notation "Z" => attempt s t c lut 0

theorem two_signs (hs : Coupled.stable s c) (hh : ¬ Fine.heavy P R) (hc : (P).clean R stock.n)
    (h : residual s d ≤ |brValue P R x + Direct.score P R|) :
    high s t c lut (Tilt.project Z 1) 6696 (level s d) R x ∨
      high s t c lut (Tilt.project Z (-1)) (-6696) (level s d) R x := by
  have hv := Fine.bounded (withRing s R) t c lut x hh
  rcases le_abs.mp h with h|h
  · left
    refine ⟨hc,reach s d _ _ _ _ _ h hv rfl ?_⟩
    rw [project_total _ _ _ _ _ _ hs,Int.cast_one,mul_one]
  right
  have hu : residual s d ≤ -brValue P R x + -Direct.score P R := by linarith only [h]
  refine ⟨hc,reach s d _ _ _ _ _ hu hv ?_ ?_⟩
  · change -6696 * brValue P R x - (stock.bkSD:ℝ)^2 * (-6696:ℝ)^2 * _ / 2 = _
    ring
  rw [project_total _ _ _ _ _ _ hs,Int.cast_neg,Int.cast_one]
  ring
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
