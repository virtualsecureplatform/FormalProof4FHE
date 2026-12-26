module
public import FormalProof4FHE.TFHE.PBSRouteStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
variable {d c : ℕ}

open Circuit.Radius (missed outputFailure)

theorem output55 (os : List Op) (h : accepts (score n) 875 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    (used55 bits rows t (score_sound rate55) os h)

theorem arbitrary55 (os : List Op) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      price (score n) 84 os + (stockLaw rows (n+1)).real (Set.ofPred (Route.residual bits t (score n) 55 os)) :=
  arbitrary bits rows t (score n) (by decide) (by decide) rate55 (score_sound rate55) os

/-- A=(a,b), B=(b,c), C=(a,c), D=(B,d), E=(D,C), F=(E,A).
At F all three pairwise NANDs are ancestors and none is redundant. -/
def triangle : List Op := [(0,4),(0,1),(1,6),(2,4),(2,3),(0,1)]

set_option maxRecDepth 4096 in
theorem outside : ¬ Radius.accepts 3 triangle ∧ ¬ Slide.check 3 triangle := by decide +kernel

set_option maxRecDepth 4096 in
theorem triangle_check : accepts (score 3) 4095 triangle ∧
    total (score 3) triangle + triangle.length * 84 ≤ 959 := by decide +kernel

set_option maxRecDepth 4096 in
theorem triangle_cost : total (score 3) triangle = 12 ∧ score 3 triangle.tail (0,4) = 4 := by
  decide +kernel

theorem triangle55 (b : Fin 4 → Bool) :
    (stockLaw rows 4).real (Set.ofPred (outputFailure b t triangle)) ≤ 1/2^40 :=
  single b rows t (score_sound rate55) _ triangle_check.1 triangle_check.2

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
