module
public import FormalProof4FHE.TFHE.PBSRoutePull
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

/-- One path through the program suffices to bound a single lost translation.
The sentinel is above all usable budgets. -/
def seek (n : ℕ) : ℕ → List Op → Op → ℕ
  | 0,_,_ => 4096
  | fuel+1,os,o =>
    if firstRead n os o then 1
    else
      let leg := fun i =>
        if Slide.ready os i then seek n fuel (pullAt os i).2 (pullAt os i).1 else 4096
      min (leg o.1) (leg o.2) + 1

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem seek_bound (fuel : ℕ) (os : List Op) (o : Op)
    (hn : os.length ≤ 846) (hc : seek n fuel os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (stuck bits t os o)) ≤ (seek n fuel os o : ℝ)/2^50 := by
  induction fuel generalizing os o with
  | zero => simp only [seek,lt_self_iff_false] at hc
  | succ fuel ih =>
    rw [seek] at hc ⊢
    by_cases hr : firstRead n os o
    · simp only [hr,↓reduceIte]
      exact (source_bound bits rows t os o hr hn).trans (by norm_num)
    simp only [hr,↓reduceIte] at hc ⊢
    let leg := fun i =>
      if Slide.ready os i then seek n fuel (pullAt os i).2 (pullAt os i).1 else 4096
    have step (i : ℕ) (hi : readsLast (relocate i o)) (hk : leg i + 1 < 4096) :
        (stockLaw rows (n+1)).real (Set.ofPred (stuck bits t os o)) ≤ ((leg i + 1 : ℕ):ℝ)/2^50 := by
      unfold leg at hk ⊢
      split at hk
      next h =>
        simp only [h,↓reduceIte,Nat.cast_succ,add_div]
        refine (via_bound bits rows t os o i h hi hn).trans (add_le_add ?_ le_rfl)
        have hl := (pull_spec os i h).2
        exact ih _ _ (by omega) (by omega)
      omega
    change min (leg o.1) (leg o.2) + 1 < 4096 at hc
    change _ ≤ ((min (leg o.1) (leg o.2) + 1:ℕ):ℝ)/2^50
    rcases le_total (leg o.1) (leg o.2) with hh|hh
    · rw [min_eq_left hh] at hc ⊢
      exact step _ (.inl (by simp [relocate,liftIndex])) hc
    rw [min_eq_right hh] at hc ⊢
    exact step _ (.inr (by simp [relocate,liftIndex])) hc

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
