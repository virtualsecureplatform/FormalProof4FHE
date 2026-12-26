module
public import FormalProof4FHE.TFHE.PBSPivotWire
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Branch (priced best_priced lift_priced reduced_priced)
variable {n d k c f : ℕ}

def units (m : ℕ) := (3*(m+1)+127)/128

theorem to_units (m : ℕ) : 3 * allowance (m+1) ≤ (units m:ℝ)/2^50 := by
  have h : (3:ℝ) * (m+1) ≤ (units m:ℝ)*128 := by
    exact_mod_cast (show 3 * (m+1) ≤ units m * 128 by unfold units; omega)
  rw [allowance,Nat.cast_add,Nat.cast_one]
  linarith

theorem units_le (m : ℕ) (h : m ≤ 4932) : units m ≤ 116 := by unfold units; omega

theorem missing_bound (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Twiddles)
    (os : List Op) (o : Op) (h : fits n os (ordered o)) :
    (stockLaw r (n+1)).real {v | ¬ FourStep.verified b t os o v} ≤
      (units os.length:ℝ)/2^50 := (missing b r t os o h).trans (to_units _)

def directCost (n c : ℕ) : Route.Score := fun os o =>
  if fits n os (ordered o) then units os.length + c else 4096

theorem direct_ok {d c : ℕ} (hr : FourStep.Rate d c) : priced n d (directCost n c) := by
  intro b r t os o h
  rw [directCost] at h ⊢
  split at h
  next hf =>
    rw [ite_eq_left hf,Nat.cast_add,add_div]
    have hu := (measureReal_union_le _ _).trans
      (add_le_add (missing_bound b r t os o hf) (hr b r t os o))
    refine (measureReal_mono ?_).trans hu
    exact fun _ hv => or_iff_not_imp_left.mpr fun h => ⟨hv.1,hv.2,not_not.mp h⟩
  omega

def score (n c f : ℕ) : Route.Score := Route.best (Branch.lift f (Cross.score n))
  (Route.best (directCost n c) (Route.reduced n (directCost n c)))

theorem scored (hc : Tilt.check d k c f) : priced n d (score n c f) :=
  best_priced (lift_priced (Cross.score_sound (Tilt.priced hc).2))
    (best_priced (direct_ok (Tilt.priced hc).1) (reduced_priced (direct_ok (Tilt.priced hc).1)))

theorem covered (os : List Op) (o : Op) (h : fits n os (ordered o)) : score n c f os o ≤ 116 + c := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  rw [directCost,ite_eq_left h]
  exact Nat.add_le_add (units_le _ h.1) le_rfl

theorem sliced (os : List Op) (o : Op)
    (h : fits n (Cone.code n os o) (ordered (Cone.root n os o))) : score n c f os o ≤ 116 + c := by
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  rw [Route.reduced,directCost,ite_eq_left h]
  exact Nat.add_le_add (units_le _ h.1) le_rfl
end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
