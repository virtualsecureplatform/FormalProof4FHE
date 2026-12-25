module
public import FormalProof4FHE.TFHE.PBSPreciseReach
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem each596 (os : List Op) (h : ∀ p o q, os = p ++ o::q →
    (Cone.distinct n (Cone.schedule n q o)).length ≤ 596) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) := by
  apply each bits rows t os
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih (fun p a q he => h (o::p) a q (by simp [he])), Or.inr (Or.inr ?_)⟩
    exact h [] o os rfl

theorem paths (os : List Op) (h : Pivot.cones n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) := by
  apply each bits rows t os
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    exact ⟨ih h.1,Or.inr (Or.inl (Pivot.fits_start _ _ h.2.1 (Nat.le_of_succ_le_succ h.2.2)))⟩

theorem numbered72 (g : List Op) (hv : Program.valid (n+1) g) (hg : g.length ≤ 605) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t 72 g)) ≤
      g.length / 2^40 := by
  have he := all72 bits rows t (Program.program (n+1) g) (by rwa [Program.length_program])
  rw [Program.length_program,mul_one_div] at he
  refine (measureReal_mono ?_).trans he
  exact fun v hv' => (Program.equivalent bits t g hv v).mp hv'
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
