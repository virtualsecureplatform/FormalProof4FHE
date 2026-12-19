module
public import FormalProof4FHE.TFHE.PBSDenseCut
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
open Coupled (attempt gain)

def threshold (d : ℕ) : ℝ :=
  6696 * (Coupled.residual d:ℝ) - (stock.bkSD:ℝ)^2 * 6696^2 * (Dense.bound:ℝ)/2 - 1/2

theorem reach (d : ℕ) (r z v e u : ℝ)
    (h : (Coupled.residual d:ℝ) ≤ r + z) (hv : v ≤ (Dense.bound:ℝ))
    (he : e = 6696*r - (stock.bkSD:ℝ)^2 * 6696^2 * v/2) (hu : u = 6696*z) :
    threshold d + 1/2 ≤ e + u := by
  unfold threshold
  rw [he,hu]
  linarith only [h,mul_le_mul_of_nonneg_left hv (sq_nonneg (stock.bkSD:ℝ))]

variable (R : RingTape) (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (d : ℕ) (x : Tape stock)
local notation "P" => attempt s t c lut (words x)
local notation "Z" => attempt s t c lut 0

theorem signed (hs : Coupled.stable s c) (hh : ¬ Dense.heavy P R) (hc : (P).clean R stock.n)
    (h : (Coupled.residual d:ℝ) ≤ |brValue P R x + Direct.score P R|) :
    high s t c lut (project Z 1) 6696 (threshold d) R x ∨
      high s t c lut (project Z (-1)) (-6696) (threshold d) R x := by
  have hv := Dense.bounded (withRing s R) t c lut x hh
  rcases le_abs.mp h with h|h
  · left
    refine ⟨hc,reach d _ _ _ _ _ h hv rfl ?_⟩
    rw [project_total _ _ _ _ _ _ hs,Int.cast_one,mul_one]
  right
  have hu : (Coupled.residual d:ℝ) ≤ -brValue P R x + -Direct.score P R := by linarith only [h]
  refine ⟨hc,reach d _ _ _ _ _ hu hv ?_ ?_⟩
  · change -6696 * brValue P R x - (stock.bkSD:ℝ)^2 * (-6696:ℝ)^2 * _ / 2 = _
    ring
  rw [project_total _ _ _ _ _ _ hs,Int.cast_neg,Int.cast_one]
  ring

end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
