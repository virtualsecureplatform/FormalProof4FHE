module
public import FormalProof4FHE.TFHE.PBSBasinStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 8192
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)

theorem third :
    Overflow.value rows t b 2 (2^154) ≤ 3/2^41 := by
  rw [show (2:ℝ)^154 = 2^51*2^103 by norm_num]
  refine (step rows t b 1 (by positivity) (by positivity)).trans ?_
  exact (add_le_add (Overflow.second rows t b (by positivity)) le_rfl).trans (by norm_num)

/-- A certificate independent of the rank or the ordering of the
observed mask translations. -/
theorem four :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain 4))) ≤ 1/2^39 := by
  refine (Overflow.joint rows t b le_rfl (by decide) Mixed.at42 3 2 le_rfl
    (by positivity : (0:ℝ) ≤ 2^154)).trans ?_
  exact (add_le_add le_rfl (add_le_add le_rfl (third rows t b))).trans
    (by norm_num [Overflow.entry])
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
