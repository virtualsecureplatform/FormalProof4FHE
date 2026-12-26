module
public import FormalProof4FHE.TFHE.PBSStarScore
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable (rows : RowLaws stock) (t : Twiddles)

open Verified (diamond reunion diamond_logic)

theorem diamond_check : check (Star.step 1) 1 193 165 (Cone.distinct 1 diamond) (2^39) := by
  decide +kernel

theorem diamond65 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure b t 65 diamond)) ≤ 1/2^40 :=
  single _ b rows t step_valid (by decide) (by decide) Tilt.check65 _ diamond_check

theorem xor65 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real {v | ¬ Tilt.wordOK 65 (secret v.1)
      (wires (secret v.1) t (Circuit.inputs b v.1 v.2.1) diamond v.2.2 0)
      (Bool.xor (b 0) (b 1))} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (diamond65 rows t b)
  intro v hv
  exact ⟨0,by decide,by rw [diamond_logic]; exact hv⟩

theorem reunion_check : check (Star.step 0) 0 193 165 (Cone.distinct 0 reunion) (2^39) := by
  decide +kernel

theorem reunion65 (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 65 reunion)) ≤ 1/2^40 :=
  single _ b rows t step_valid (by decide) (by decide) Tilt.check65 _ reunion_check

theorem diamond66 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure b t 66 diamond)) ≤ 4/2^40 :=
  (outputs66 _ b rows t step_valid diamond (by decide +kernel)).trans
    (by norm_num [diamond])

theorem reunion66 (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 66 reunion)) ≤ 4/2^40 :=
  (outputs66 _ b rows t step_valid reunion (by decide +kernel)).trans
    (by norm_num [reunion])
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
