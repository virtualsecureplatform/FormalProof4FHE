module
public import FormalProof4FHE.TFHE.PBSParityExamples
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

set_option maxRecDepth 20000
set_option exponentiation.threshold 8192

theorem limit {e m : ℕ} (h : bill m ≤ 1/2^e) :
    reserve m ≤ 1/2^e := by
  rw [←bill_eq]
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact hh

theorem first4096 : reserve 4096 ≤ 1/2^249 := limit (by decide +kernel)
theorem first4800 : reserve 4800 ≤ 1/2^102 := limit (by decide +kernel)
theorem first5000 : reserve 5000 ≤ 1/2^61 := limit (by decide +kernel)
theorem first5100 : reserve 5100 ≤ 1/2^40 := limit (by decide +kernel)

theorem last4096 (xs ys : List Op) (hl : Fiber.linked ys) (hn : ys.length ≤ 4096) :
    |Hybrid.shared t d bits rows (ys ++ xs) - early t d bits rows xs ys| ≤ 1/2^249 :=
  (trim_bound t d bits rows xs ys hl (by omega)).trans
    ((reserve_mono hn).trans first4096)

theorem last5000 (xs ys : List Op) (hl : Fiber.linked ys) (hn : ys.length ≤ 5000) :
    |Hybrid.shared t d bits rows (ys ++ xs) - early t d bits rows xs ys| ≤ 1/2^61 :=
  (trim_bound t d bits rows xs ys hl (by omega)).trans
    ((reserve_mono hn).trans first5000)

theorem through5000 (hl : Fiber.linked os) (hn : os.length ≤ 5000) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^61 := by
  refine (program t 55 bits rows os Hybrid.budget55 hl (by omega)).trans ?_
  have hx : (os.length:ℝ) ≤ 5000 := by exact_mod_cast hn
  refine (add_le_add (reserve_mono hn) (mul_le_mul_of_nonneg_right hx (by positivity))).trans ?_
  have hh := (Rat.cast_le (K := ℝ)).mpr (show bill 5000 + 5000*(1/2^102) ≤ 1/2^61 by decide +kernel)
  rw [Rat.cast_add,bill_eq] at hh
  push_cast at hh
  exact hh
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
