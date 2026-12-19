module
public import FormalProof4FHE.TFHE.PBSBranchPrice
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

variable {d c : ℕ}

theorem old_miss (os : List Op) (o : Op) (v : Batch (n+1))
    (h : FourStep.miss d bits t os o v) : Coupled.fault d bits t os o v :=
  ⟨Radius.shrink (by decide) (by decide) h.1,Radius.shrink (by decide) (by decide) h.2.1,h.2.2⟩

def lift (c : ℕ) (f : Route.Score) : Route.Score := fun os o => f os o + c

theorem lift_priced {f : Route.Score} (hf : Route.Sound n d c f) : priced n d (lift c f) := by
  intro b r t os o h
  rw [lift] at h ⊢
  rw [Nat.cast_add]
  refine (measureReal_mono ?_).trans (hf b r t os o (by omega))
  exact fun v hv => ⟨hv.1,old_miss b t os o v hv.2⟩

theorem best_priced {f g : Route.Score} (hf : priced n d f) (hg : priced n d g) :
    priced n d (Route.best f g) := by
  intro b r t os o h
  rw [Route.best] at h ⊢
  rcases le_total (f os o) (g os o) with hl|hl
  · rw [min_eq_left hl] at h ⊢
    exact hf b r t os o h
  rw [min_eq_right hl] at h ⊢
  exact hg b r t os o h

theorem reduced_priced {f : Route.Score} (hf : priced n d f) :
    priced n d (Route.reduced n f) := by
  intro b r t os o h
  refine (measureReal_mono ?_).trans (hf b r t (Cone.code n os o) (Cone.root n os o) h)
  exact fun v hv => ⟨hv.1,(FourStep.miss_cone b t os o v).mpr hv.2⟩

def score (n : ℕ) : Route.Score := Route.best (lift 84 (Cross.score n))
  (Route.best (directCost n 113) (Route.reduced n (directCost n 113)))

theorem scored : priced n 55 (score n) :=
  best_priced (lift_priced (Cross.score_sound Coupled.rate55))
    (best_priced (direct_ok FourStep.rate55) (reduced_priced (direct_ok FourStep.rate55)))

theorem includes (os : List Op) (o : Op) (h : Cross.score n os o ≤ 875) :
    score n os o ≤ 959 :=
  (min_le_left _ _).trans (show Cross.score n os o + 84 ≤ 959 by omega)

theorem covered (os : List Op) (o : Op) (h : fits n os (ordered o)) : score n os o ≤ 882 := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  rw [directCost,ite_eq_left h]
  have hh := units_le os.length h.1
  omega

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
