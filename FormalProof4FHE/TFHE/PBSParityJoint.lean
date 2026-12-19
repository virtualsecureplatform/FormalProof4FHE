module
public import FormalProof4FHE.TFHE.PBSParityTerminal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

theorem joint42 (hl : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ 1/2^178 := by
  refine (linked42 t bits rows os hl (by omega)).trans ?_
  have he : (os.length:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)

theorem joint44 (hl : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ 1/2^172 := by
  refine (linked44 t bits rows os hl (by omega)).trans ?_
  have he : (os.length:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)

theorem joint46 (hl : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤ 1/2^153 := by
  refine (linked46 t bits rows os hl (by omega)).trans ?_
  have he : (os.length:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)

theorem joint48 (hl : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ 1/2^136 := by
  refine (linked48 t bits rows os hl (by omega)).trans ?_
  have he : (os.length:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)

theorem joint55 (hl : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^90 := by
  refine (linked55 t bits rows os hl (by omega)).trans ?_
  have he : (os.length:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)

theorem joint69 (hl : Fiber.linked os) (hn : os.length ≤ 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^37 := by
  refine (linked69 t bits rows os hl (by omega)).trans ?_
  have he : (os.length:ℝ) ≤ 4096 := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
