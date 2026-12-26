module
public import FormalProof4FHE.TFHE.PBSBranchVia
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

def absent (os : List Op) (i : ℕ) (v : Batch (n+1)) :=
  ¬ FourStep.producer (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2 os i

theorem budget_le {i j : ℕ} (h : i ≤ j) : budget i ≤ budget j :=
  add_le_add le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (by positivity))

theorem wire_bound (os : List Op) (i : ℕ)
    (hn : os.length ≤ 2501) (hc : Route.wireCost n os i < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (absent bits t os i)) ≤ budget (os.length-i) := by
  induction os generalizing i with
  | nil =>
    have he : Set.ofPred (absent bits t [] i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h trivial
    rw [he,measureReal_empty]
    unfold budget
    positivity
  | cons p os ih =>
    rw [List.length_cons] at hn ⊢
    cases i with
    | zero => exact seek_bound bits rows t _ os p (by omega) hc
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega) hc

def loss (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ absent bits t os o.2 v ∧ locked bits t os o v

theorem latest (p : Op) (os : List Op) (o : Op) (h : o.2 = 0) :
    (stockLaw rows (n+1)).real (Set.ofPred (loss bits t (p::os) o)) ≤
      2^(os.length+1)/2^2543 := by
  refine (measureReal_mono ?_).trans (Signed.block_bound bits rows t os p o (.inr h))
  intro v hv
  obtain ⟨hp,ht⟩ := hv
  rw [h] at hp
  exact ⟨not_not.mp hp,ht⟩

theorem needs (os : List Op) (o : Op) (v : Batch (n+1)) (h : ¬ FourStep.verified bits t os o v) :
    (absent bits t os (ordered o).1 v ∨ absent bits t os (ordered o).2 v) ∨
      loss bits t os (ordered o) v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  exact ⟨h₂,fun hp => h (FourStep.ready _ _ _ _ _ os _ (FourStep.sorted o)
    hp (not_not.mp h₁) (not_not.mp h₂))⟩

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
