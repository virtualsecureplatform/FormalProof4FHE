module
public import FormalProof4FHE.TFHE.PBSStarRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n d k c a : ℕ} (f : TestStep)

def rankScore (n : ℕ) : Route.Score := fun os o => tally f n (o::os)

theorem rank_sound (hv : valid n f) (hr : Coupled.Rate d c) :
    Route.Sound n d c (Star.rankScore f n) := by
  intro b r t os o h
  have hu := (measureReal_union_le _ _).trans
    (add_le_add (Star.rank_bound b r t f hv (o::os) h) (hr b r t os o))
  rw [add_div]
  refine (measureReal_mono ?_).trans hu
  exact fun v hv => Coupled.split d b t os o v hv.1 hv.2

def score (n c a : ℕ) := Route.best (Pivot.score n c a)
  (Branch.lift a (Route.best (Star.rankScore f n) (Route.reduced n (Star.rankScore f n))))

theorem scored (hv : valid n f) (hc : Tilt.check d k c a) : Branch.priced n d (Star.score f n c a) :=
  Branch.best_priced (Pivot.scored hc) (Branch.lift_priced
    (Route.best_sound (Star.rank_sound f hv (Tilt.priced hc).2)
      (Route.reduced_sound (Star.rank_sound f hv (Tilt.priced hc).2))))

variable (b : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem outputs66 (hv : valid n f) (os : List Op)
    (h : Route.accepts (Star.score f n 735 707) 959 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t 66 os)) ≤ os.length * (1/2^40) :=
  Verified.outputs b rows t (by decide) (by decide) Tilt.check66 _
    (scored f hv Tilt.check66) 959 le_rfl os h

def check (n c a : ℕ) (os : List Op) (q : ℕ) := decide
  (Route.accepts (Star.score f n c a) 4095 os ∧ Verified.amount (Star.score f n c a) os ≤ q)

theorem compact (hv : valid n f) (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (q : ℕ) (h : check f n c a (Cone.distinct n os) q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t d os)) ≤ (q:ℝ)/2^79 := by
  obtain ⟨hh,hm⟩ := of_decide_eq_true h
  refine (measureReal_mono ?_).trans
    ((Verified.sum_bound b rows t _ h₀ hd hc (scored f hv hc) 4095 (by decide) _ hh).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num)))
  exact fun v h => Tilt.missed b t h₀ _ v (Tilt.compact b t h₀ os v h)

theorem single (hv : valid n f) (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (h : check f n c a (Cone.distinct n os) (2^39)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure b t d os)) ≤ 1/2^40 :=
  (compact f b rows t hv h₀ hd hc os _ h).trans (by norm_num)
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
