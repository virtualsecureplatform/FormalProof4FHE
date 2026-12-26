module
public import FormalProof4FHE.TFHE.PBSBranchSingle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- A gate can be charged in isolation if its reduced ancestor program
can be traversed by starting branches or reading the latest result. -/
theorem cone (os : List Op) (o : Op) (h : start n (Cone.schedule n os o))
    (hn : (Cone.schedule n os o).length ≤ 2502) :
    score n os o ≤ 882 := by
  rw [Cone.schedule,List.length_cons] at hn
  have hf := fits_start (Cone.code n os o) (Cone.root n os o) h (by omega)
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  rw [Route.reduced,directCost,ite_eq_left hf]
  have hl := units_le _ hf.1
  omega

def schedule (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => schedule n os ∧ start n (Cone.schedule n os o) ∧ (Cone.schedule n os o).length ≤ 2502

theorem schedule_ok (os : List Op) (h : schedule n os) : accepts n os := by
  induction os with
  | nil => exact trivial
  | cons o os ih => exact ⟨ih h.1,(cone os o h.2.1 h.2.2).trans (by decide)⟩

theorem scheduled (os : List Op) (h : schedule n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure bits t os)) ≤
      os.length * (1/2^40) :=
  outputs bits rows t os (schedule_ok os h)

set_option maxRecDepth 4096 in
theorem example_check : accepts 2 Slide.forks ∧ total (score 2) Slide.forks ≤ 959 := by
  decide +kernel

theorem example55 (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Radius.outputFailure b t Slide.forks)) ≤ 1/2^40 :=
  single b rows t _ example_check.1 example_check.2

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
