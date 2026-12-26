module
public import FormalProof4FHE.TFHE.PBSSlopeAncestor
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem each1356 (os : List Op) (h : ∀ p o q, os = p ++ o::q →
    (Cone.distinct n (Cone.schedule n q o)).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      os.length * (1/2^41) := by
  apply each bits rows t os
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih (fun p a q he => h (o::p) a q (by simp [he])), ?_⟩
    exact h [] o os rfl

theorem numbered76 (g : List Op) (hv : Program.valid (n+1) g) (hg : g.length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t 76 g)) ≤
      g.length / 2^41 := by
  have he := all76 bits rows t (Program.program (n+1) g) (by rwa [Program.length_program])
  rw [Program.length_program,mul_one_div] at he
  refine (measureReal_mono ?_).trans he
  exact fun v hv' => (Program.equivalent bits t g hv v).mp hv'
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
