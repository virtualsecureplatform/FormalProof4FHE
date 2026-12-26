module
public import FormalProof4FHE.TFHE.PBSCrossProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- Charge one unit for the entire initial collection of distinct primary
pairs, then one per supported consumer. -/
def rankCost (n : ℕ) : List Op → ℕ
  | [] => 0
  | o::os =>
    if os.length ≤ 1093 ∧ front n (o::os) then 1
    else if os.length ≤ 846 ∧ Slide.step n os o then rankCost n os + 1
    else 4096

theorem rank_bound (os : List Op) (h : rankCost n os < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ (rankCost n os:ℝ)/2^50 := by
  induction os with
  | nil => simpa only [rankCost,List.length_nil,Nat.cast_zero,zero_mul,zero_div] using
      (Fiber.rank_bound bits rows t [] trivial (by decide))
  | cons o os ih =>
    rw [rankCost] at h ⊢
    split at h
    next hf =>
      simp only [hf,true_and,↓reduceIte,Nat.cast_one]
      exact front_bound bits rows t _ hf.2 (Nat.succ_le_succ hf.1)
    next hf =>
      simp only [hf,↓reduceIte]
      split at h
      next hu =>
        simp only [hu,true_and,↓reduceIte,Nat.cast_succ,add_div]
        refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
          (ih (by omega)) (Slide.step_bound bits rows t os o hu.2 hu.1)))
        exact fun v hv => failed_step bits t os o v hv
      omega

def rankScore (n : ℕ) : Route.Score := fun os o => rankCost n (o::os)

theorem rank_sound {d c : ℕ} (hr : Coupled.Rate d c) : Route.Sound n d c (rankScore n) := by
  intro b r t os o h
  have hu := (measureReal_union_le _ _).trans
    (add_le_add (Cross.rank_bound b r t (o::os) h) (hr b r t os o))
  rw [add_div]
  refine (measureReal_mono ?_).trans hu
  exact fun v hv => Coupled.split d b t os o v hv.1 hv.2

def score (n : ℕ) := Route.best (Route.score n)
  (Route.best (rankScore n) (Route.reduced n (rankScore n)))

theorem score_sound {d c : ℕ} (hr : Coupled.Rate d c) : Route.Sound n d c (score n) :=
  Route.best_sound (Route.score_sound hr)
    (Route.best_sound (rank_sound hr) (Route.reduced_sound (rank_sound hr)))

theorem score_le (n : ℕ) (os : List Op) (o : Op) : score n os o ≤ Route.score n os o :=
  min_le_left _ _

theorem covers (limit : ℕ) (os : List Op) (h : Route.accepts (Route.score n) limit os) :
    Route.accepts (score n) limit os := by
  induction os with
  | nil => exact trivial
  | cons o os ih => exact ⟨ih h.1,(score_le n os o).trans h.2⟩

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
