module
public import FormalProof4FHE.TFHE.PBSTiltWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit
set_option exponentiation.threshold 8192
variable {n d k c f : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem linked (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : check d k c f) (os : List Op)
    (h : Fiber.linked os) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t d v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) + 1/2^80 +
        2^os.length/2^2543 + os.length * (c:ℝ)/2^50 :=
  FourStep.joint bits rows t h₀ hd (priced hc).1 os h

/-- Two sufficient conditions avoid bit-by-bit evaluation of the number
of gates. Small programs pay for the common terms even for a single gate.
Longer programs can amortize them over at least 2500 gates. -/
theorem linked_bound (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : check d k c f)
    (u m : ℕ)
    (h₁ : 1/2^44 + 1/2^630 + 1/2^79 + 1/2^80 + (2:ℝ)^2499/2^2543 + (c:ℝ)/2^50 ≤ 1/2^u)
    (h₂ : 1/2^44 + 1/2^630 + 2500*(1/2^79) + 1/2^80 + (2:ℝ)^m/2^2543 +
      2500*(c:ℝ)/2^50 ≤ 2500*(1/2^u)) (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ m) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t d v os} ≤ os.length * (1/2^u) := by
  by_cases he : os = []
  · simp [he,Radius.missed]
  refine (linked bits rows t h₀ hd hc os h).trans ?_
  have hl : (1:ℝ) ≤ os.length := by exact_mod_cast List.length_pos_of_ne_nil he
  have hv : (0:ℝ) ≤ 1/2^u - (1/2^79 + (c:ℝ)/2^50) := by linarith only [h₁]
  by_cases hh : os.length ≤ 2499
  · have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh
    linarith only [h₁,hp,mul_le_mul_of_nonneg_right hl hv]
  have hr : (2500:ℝ) ≤ os.length := by exact_mod_cast lt_of_not_ge hh
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  linarith only [h₂,hp,mul_le_mul_of_nonneg_right hr hv]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
