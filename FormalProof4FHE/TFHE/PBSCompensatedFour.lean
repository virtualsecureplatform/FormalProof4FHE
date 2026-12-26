module
public import FormalProof4FHE.TFHE.PBSCompensatedFive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
set_option exponentiation.threshold 8192
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)

theorem four {d e : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain 4))) ≤
      Overflow.entry + (a*c*((3:ℕ)*(1/2^e)) +
        (8357/(4*a) + a*(6964/(4*c)))) := by
  refine (Overflow.joint rows t b hd hu h 3 2 le_rfl (mul_nonneg ha.le hc.le)).trans ?_
  have hv := (Basin.step rows t b 1 ha.le hc).trans
    (add_le_add (Overflow.second rows t b ha) le_rfl)
  exact add_le_add le_rfl (add_le_add le_rfl hv)

theorem four42 :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain 4))) ≤ 1/2^43 :=
  (four rows t b (by decide) (by decide) reference42
    (by positivity : (0:ℝ) < 2^55) (by positivity : (0:ℝ) < 2^111)).trans
    (by norm_num [Overflow.entry])

theorem four44 :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain 4))) ≤ 1/2^41 :=
  (four rows t b (by decide) (by decide) reference44
    (by positivity : (0:ℝ) < 2^54) (by positivity : (0:ℝ) < 2^108)).trans
    (by norm_num [Overflow.entry])
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
