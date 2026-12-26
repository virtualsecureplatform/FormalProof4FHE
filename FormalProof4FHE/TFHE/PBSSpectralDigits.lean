module
public import FormalProof4FHE.TFHE.PBSSpectralStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
def digitArray (d : RoundIdx → Stored) : Family :=
  fun i z => decompose stock.bgBits stock.levels (d i) z.1 z.2

def within (p : Trial) (R : RingTape) :=
  squares (digitArray (diff p R)) ≤ 1360800000

theorem digit_sum (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (x : Tape stock) :
    squares (digitArray (s.diff (backend t s) c (words x) lut)) =
      Energy.squares (Energy.weight s t c lut) (brTerms stock) x := by
  rw [Energy.squares,Energy.reindex,squares]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Energy.row_eq]
  rfl

theorem retained {n : ℕ} (hn : (Dyadic.bound n:ℝ) ≤ 1360800000)
    (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (x : Tape stock) (R : RingTape)
    (h : ¬Dyadic.heavy n (Coupled.attempt s t c lut (words x)) R) :
    within (Coupled.attempt s t c lut (words x)) R := by
  have hg := (Dyadic.bounded n (withRing s R) t c lut x h).trans hn
  rw [←digit_sum] at hg
  exact hg
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
