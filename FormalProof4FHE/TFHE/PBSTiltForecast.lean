module
public import FormalProof4FHE.TFHE.PBSTiltTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Coupled (attempt)

/-- A signed projection on the current accumulator and the log moment
charged at this round. Both functions are fixed before sampling the row tape. -/
structure Forecast where
  term : RoundIdx → Stored → ℝ
  price : RoundIdx → ℝ

structure Works (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (w : Forecast) : Prop where
  test : ∀ i y, (attempt s t c lut y).Test (w.price i) (fun u => Real.exp (w.term i u))
  zero : ∀ i, angle (attempt s t c lut 0).addr i % 2048 = 0 → ∀ u, w.term i u = 0

variable (p : Trial) (w : Forecast)

def total (R : RingTape) (k : ℕ) :=
  ∑ j ∈ Finset.range k,
    if h : j < stock.n then w.term ⟨j,h⟩ (p.state R j) else 0

theorem total_resample (R : RingTape) (i : RoundIdx) (W : Block) :
    total p w (Function.update R i W) (i.val+1) =
      total p w R i.val + w.term i (p.state R i.val) := by
  rw [total, Finset.sum_range_succ, dite_eq_left i.isLt, p.state_update _ _ _ le_rfl]
  refine congrArg (· + w.term i (p.state R i.val)) ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.state_update R i W (Finset.mem_range.mp hj).le]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
