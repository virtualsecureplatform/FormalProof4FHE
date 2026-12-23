module
public import FormalProof4FHE.TFHE.PBSBranchAny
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

theorem paths_ok (os : List Op) (o : Op) (h : Route.paths n os o < 4096)
    (hn : os.length ≤ 846) : fits n os (ordered o) := by
  rw [Route.paths,Route.pairCost] at h
  split at h
  next he =>
    rw [fits,he]
    exact ⟨by omega,by omega,by omega,by omega⟩
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem estimate_ok (os : List Op) (o : Op) (h : Route.estimate n os o < 4096) :
    Route.estimate n os o ≤ 847 ∨ directCost n 113 os o ≤ 882 := by
  by_cases hs : Slide.check n (o::os)
  · left
    rw [Route.estimate] at h ⊢
    split at h
    next hn =>
      rw [ite_eq_left hn,ite_eq_left hs]
      exact (min_le_left _ _).trans (by omega)
    omega
  right
  rw [Route.estimate] at h
  split at h
  next hn =>
    rw [directCost,ite_eq_left (paths_ok os _ h hn)]
    have hl := units_le os.length (by omega)
    omega
  omega

theorem rank_le (os : List Op) (h : Cross.rankCost n os < 4096) :
    Cross.rankCost n os ≤ os.length := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [Cross.rankCost] at h ⊢
    rw [List.length_cons]
    split at h
    next ht => rw [ite_eq_left ht]; omega
    next ht =>
      rw [ite_eq_right ht]
      split at h
      next hx =>
        rw [ite_eq_left hx]
        exact Nat.add_le_add_right (ih (by omega)) _
      omega

theorem rank_ok (os : List Op) (o : Op) (h : Cross.rankScore n os o < 4096) :
    Cross.rankScore n os o ≤ 847 := by
  have hl := rank_le (o::os) h
  rw [List.length_cons] at hl
  rw [Cross.rankScore,Cross.rankCost] at h ⊢
  split at h
  next ht => rw [ite_eq_left ht]; decide
  next ht =>
    rw [ite_eq_right ht]
    split at h
    next hx =>
      exact le_trans (by rw [Cross.rankCost,ite_eq_right ht] at hl; exact hl)
        (show os.length + 1 ≤ 847 from Nat.succ_le_succ hx.1)
    omega

theorem accepts_old (os : List Op) (o : Op) (h : Cross.score n os o < 4096) :
    score n os o ≤ 931 := by
  simp only [Cross.score,Route.score,Route.best,Route.reduced,min_lt_iff] at h
  rcases h with (h|h)|(h|h)
  · have he := estimate_ok os o h
    simp only [score,lift,Cross.score,Route.score,Route.best]
    omega
  · have he := estimate_ok _ _ h
    simp only [score,lift,Cross.score,Route.score,Route.best,Route.reduced]
    omega
  · have he := rank_ok os o h
    simp only [score,lift,Cross.score,Route.best]
    omega
  have he := rank_ok _ _ h
  simp only [score,lift,Cross.score,Route.best,Route.reduced]
  omega

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
