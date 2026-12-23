module
public import FormalProof4FHE.TFHE.PBSPriorityGeometric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
variable {n : ℕ} (k : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => stockLaw rows (n+1)
local notation "I" => Signed.interrupted bits t

variable {l : ℕ} (hk : k ≤ 2758) (hm : k+2 ≤ l) (hu : l ≤ 5517)
include hk hm hu

theorem past (os : List Op) (hl : Fiber.linked os) (hg : l ≤ os.length) :
    (μ).real (Set.ofPred (problem k bits t os)) ≤
      AngleCount.reserve l + charge k l + budget k os.length := by
  induction os with
  | nil => simp at hg;omega
  | cons o os ih =>
    rcases hg.eq_or_lt with h|h
    · subst l
      exact (boundary k bits rows t _ hl hm hu).trans
        (le_add_of_nonneg_right (budget_nonneg _ _))
    cases os with
    | nil => simp at h;omega
    | cons p os =>
      rw [Fiber.linked] at hl
      have hp := hl.1.resolve_left (List.cons_ne_nil _ _)
      have hf := ih hl.2 (Nat.le_of_lt_succ h)
      refine (step k bits rows t hk os p o hp).trans ((add_le_add hf le_rfl).trans ?_)
      rw [add_assoc]
      exact add_le_add le_rfl (addition k (os.length+1) (by omega))

/-- One common exceptional set for the early steps, plus a geometric
sum over later interruptions. -/
theorem linked_bound (os : List Op) (hl : Fiber.linked os) :
    (μ).real (Set.ofPred (I os)) ≤ AngleCount.reserve l + charge k l + budget k os.length := by
  by_cases hg : l ≤ os.length
  · exact (measureReal_mono (fun v hv => Or.inl hv)).trans (past k bits rows t hk hm hu os hl hg)
  exact (AngleCount.interrupted_bound bits rows t os hl (by omega)).trans
    (((AngleCount.growing (by omega : os.length ≤ l)).trans
      (le_add_of_nonneg_right (charge_nonneg _ _ hm))).trans
      (le_add_of_nonneg_right (budget_nonneg _ _)))
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
