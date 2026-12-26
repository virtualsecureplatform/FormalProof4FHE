module
public import FormalProof4FHE.TFHE.PBSMirrorLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable {n : ℕ}

theorem sound : Route.Sound n 66 687 (Chronology.cost n) := by
  intro b r t os o _
  rw [add_div,Chronology.cost]
  exact (ordinary b r t os o).trans
    (add_le_add (Chronology.risk_bound _) (by norm_num))

def cones (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => cones n os ∧ (Cone.distinct n (Cone.schedule n os o)).length ≤ 595

theorem each (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
    (os : List Op) (h : cones n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤
      os.length * (1/2^40) := by
  refine Verified.outputs bits rows t (by decide) (by decide) Tilt.check66 _
    (Branch.lift_priced (Route.reduced_sound sound)) 943 (by decide) os ?_
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih h.1,?_⟩
    have hl := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le_sub_right h.2 587)
    have hh : Route.reduced n (Chronology.cost n) os o ≤ 256 := hl
    exact Nat.add_le_add hh (le_refl 687)
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
