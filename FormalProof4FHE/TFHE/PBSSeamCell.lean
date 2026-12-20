module
public import FormalProof4FHE.TFHE.PBSSeamSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) {u v : Vector}
variable (p : Z)
set_option exponentiation.threshold 8192

def frame (u : Vector) := ((Scalar.sample s p u).1,bins u)

theorem close (h : frame s p u = frame s p v) : Polar.rank s u ≤ Polar.rank s v + 64 := by
  have hh := Scalar.body s p u v
  have hb := hh.trans (((congruent s u).sub (congruent s v)).symm)
  exact Polar.scalar_cell _ _ _ _ _ _ _ (congrArg Prod.fst h) hb
    (relation s (congrArg Prod.snd h)) (Polar.bound _ _) (Polar.bound _ _)

theorem peak : Peak.peak * 2048 ≤ 229 * 32^630 := by
  decide +kernel

theorem point (y : Fin 2048 × Merge.Off) :
    (𝔼 u, flag (frame s p u = y)) ≤ 229 / 2048 / Fintype.card Merge.Off := by
  refine le_trans (b := (Peak.peak:ℝ) / (Fintype.card Vector)) ?_ ?_
  · refine Polar.subset _ (Polar.code s) Peak.total Peak.interval ?_ ?_
    · exact fun _ _ hu hv => inject s (congrArg Prod.snd (hu.trans hv.symm))
    exact fun _ _ hu hv => close s p (hu.trans hv.symm)
  have hh : Peak.peak * (2048 * Fintype.card Merge.Off) ≤ 229 * Fintype.card Vector := by
    rw [Polar.off_size,Polar.vec_size,←mul_assoc,show (65536:ℕ) = 32*2048 by decide,
      mul_pow,←mul_assoc]
    exact Nat.mul_le_mul_right _ peak
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hh
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
