module
public import FormalProof4FHE.TFHE.PBSBranchWire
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

def fits (n : ℕ) (os : List Op) (o : Op) :=
  os.length ≤ 2501 ∧ Route.headCost n os o < 4096 ∧
    Route.wireCost n os o.1 < 4096 ∧ Route.wireCost n os o.2 < 4096

instance decFits (n : ℕ) (os : List Op) (o : Op) : Decidable (fits n os o) := by
  rw [fits]
  infer_instance

def obstacle (os : List Op) (o : Op) (v : Batch (n+1)) :=
  (absent bits t os o.1 v ∨ absent bits t os o.2 v) ∨ loss bits t os o v

theorem triple (os : List Op) (o : Op) (ho : o.2 ≤ o.1) (h : fits n os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (obstacle bits t os o)) ≤
      3 * budget (max 1 os.length) := by
  obtain ⟨hn,hc,hl,hr⟩ := h
  have hp := (measureReal_union_le _ _).trans
    (add_le_add (wire_bound bits rows t os _ hn hl) (wire_bound bits rows t os _ hn hr))
  rw [Route.headCost] at hc
  split at hc
  next he =>
    rcases os with _|⟨p,os⟩
    · exact False.elim (he.2 rfl)
    refine (measureReal_union_le _ _).trans
      ((add_le_add hp (latest bits rows t p os o he.1)).trans ?_)
    simp only [List.length_cons]
    have ha := budget_le (show os.length+1-o.1 ≤ max 1 (os.length+1) by omega)
    have hb := budget_le (show os.length+1-o.2 ≤ max 1 (os.length+1) by omega)
    have hh := budget_le (show os.length+1 ≤ max 1 (os.length+1) by omega)
    unfold budget at *
    linarith
  next he =>
    have hy : (stockLaw rows (n+1)).real (Set.ofPred (loss bits t os o)) ≤
        budget (os.length+1) := by
      refine (measureReal_mono ?_).trans (seek_bound bits rows t _ os o hn hc)
      exact fun _ h => h.2
    refine (measureReal_union_le _ _).trans ((add_le_add hp hy).trans ?_)
    cases os with
    | nil =>
      simp only [List.length_nil,Nat.zero_sub,zero_add,max_eq_left (Nat.zero_le 1)]
      have hh := budget_le (show 0 ≤ 1 by decide)
      linarith
    | cons p os =>
      have ht : o.2 ≠ 0 := fun h => he ⟨h,List.cons_ne_nil _ _⟩
      simp only [List.length_cons,max_eq_right (show 1 ≤ os.length+1 by omega)]
      have ha := budget_le (show os.length+1-o.1 ≤ os.length by omega)
      have hb := budget_le (show os.length+1-o.2 ≤ os.length by omega)
      unfold budget at *
      rw [pow_succ (2:ℝ) (os.length+1),pow_succ (2:ℝ) os.length]
      linarith

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
