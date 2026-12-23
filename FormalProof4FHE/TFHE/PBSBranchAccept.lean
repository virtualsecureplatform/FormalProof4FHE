module
public import FormalProof4FHE.TFHE.PBSBranchLimits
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

def accepts (n : ℕ) (os : List Op) := Route.accepts (score n) 4095 os

instance decAccepts (n : ℕ) (os : List Op) : Decidable (accepts n os) := by
  unfold accepts
  infer_instance

theorem direct_le (os : List Op) (o : Op) (h : directCost n 113 os o < 4096) :
    directCost n 113 os o ≤ 882 := by
  rw [directCost] at h ⊢
  split at h
  next hh =>
    rw [ite_eq_left hh]
    have hl := units_le _ hh.1
    omega
  omega

theorem admitted (os : List Op) (o : Op) (h : score n os o < 4096) :
    score n os o ≤ 931 := by
  simp only [score,Route.best,Route.reduced,min_lt_iff] at h
  rcases h with h|h|h
  · rw [lift] at h
    exact accepts_old os o (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((direct_le os o h).trans (by decide)))
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((direct_le _ _ h).trans (by decide)))

theorem lower (n : ℕ) (os : List Op) (o : Op) : 84 ≤ score n os o := by
  have hu : ∀ s q, 84 ≤ directCost n 113 s q := by
    intro s q
    rw [directCost]
    split <;> omega
  exact le_min (by rw [lift];omega) (le_min (hu _ _) (hu _ _))

theorem accepts_le (os : List Op) (h : accepts n os) : Route.accepts (score n) 931 os := by
  induction os with
  | nil => exact trivial
  | cons o os ih => exact ⟨ih h.1,admitted os o (Nat.lt_succ_of_le h.2)⟩

theorem reduced_gap (os : List Op) (v : Batch (n+1))
    (h : firstOpen bits t (score n) v os) :
    Route.firstOpen bits t (Cross.score n) 55 v os := by
  induction os with
  | nil => exact h
  | cons o os ih =>
    rcases h with hp|⟨hc,hp,hf,_,ht⟩
    · exact .inl (ih hp)
    refine .inr ⟨?_,hp,old_miss bits t os o v hf,(unpaid bits t 55 os o v ht).2⟩
    apply le_of_not_gt
    intro he
    have hh := accepts_old os o he
    omega

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
