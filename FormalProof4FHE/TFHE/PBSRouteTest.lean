module
public import FormalProof4FHE.TFHE.PBSRouteWire
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def untested (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ test (secret v.1) t (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1) os o v.2.2

theorem need (os : List Op) (o : Op) (v : Batch (n+1)) (h : untested bits t os o v) :
    either bits t os (ordered o) v ∨ newLoss bits t os (ordered o) v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨h₂,h₁⟩ := not_or.mp hn
  refine ⟨h₂,fun hp => h (raw _ _ _ _ _ os _ hp (not_not.mp h₁) (not_not.mp h₂) ?_)⟩
  rw [ordered]
  split
  · change o.1 ≤ o.2; omega
  omega

def paths (n : ℕ) (os : List Op) (o : Op) :=
  pairCost n os (ordered o) + headCost n os (ordered o)

theorem paths_bound (os : List Op) (o : Op) (hn : os.length ≤ 846) (hc : paths n os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (untested bits t os o)) ≤ (paths n os o : ℝ)/2^50 := by
  rw [paths] at hc ⊢
  rw [Nat.cast_add,add_div]
  exact (measureReal_mono fun v hv => need bits t os o v hv).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (pair_bound bits rows t os _ (by omega) (by omega))
      (head_bound bits rows t os _ hn (by omega))))

theorem rank (os : List Op) (o : Op) (hn : os.length ≤ 846) (hc : Slide.check n (o::os)) :
    (stockLaw rows (n+1)).real (Set.ofPred (untested bits t os o)) ≤ ((os.length+1:ℕ):ℝ)/2^50 := by
  refine (measureReal_mono ?_).trans ((Slide.rank_bound bits rows t _ hc
    (by rw [List.length_cons];omega)).trans (le_of_eq (by rw [List.length_cons];ring)))
  intro v hv hi
  rw [prior,History.independent] at hi
  exact hv (tested_of_pivot _ _ _ _ _ os o hi.2 hi.1)

/-- Either bound can be used. A successful path search needs no
linear independence check on the parts of the history it skips. -/
def estimate (n : ℕ) (os : List Op) (o : Op) :=
  if os.length ≤ 846 then
    if Slide.check n (o::os) then min (os.length+1) (paths n os o)
    else paths n os o
  else 4096

theorem estimate_bound (os : List Op) (o : Op) (hc : estimate n os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (untested bits t os o)) ≤ (estimate n os o : ℝ)/2^50 := by
  rw [estimate] at hc ⊢
  split at hc
  next hn =>
    simp only [hn,↓reduceIte]
    split at hc
    next hs =>
      simp only [hs,↓reduceIte]
      rcases le_total (os.length+1) (paths n os o) with hl|hl
      · rw [min_eq_left hl]
        exact rank bits rows t os o hn hs
      rw [min_eq_right hl] at hc ⊢
      exact paths_bound bits rows t os o hn hc
    next hs =>
      simp only [hs,↓reduceIte]
      exact paths_bound bits rows t os o hn hc
  omega

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
