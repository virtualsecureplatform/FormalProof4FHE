module
public import FormalProof4FHE.TFHE.PBSChronologyLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n d k c a : ℕ}

def score (f : Star.TestStep) (n c a : ℕ) := Route.best (Star.score f n c a)
  (Branch.lift a (Route.best (cost n) (Route.reduced n (cost n))))

theorem scored (f : Star.TestStep) (hf : Star.valid n f)
    (hc : Tilt.check d k c a) : Branch.priced n d (score f n c a) :=
  Branch.best_priced (Star.scored f hf hc) (Branch.lift_priced
    (Route.best_sound (sound (Tilt.priced hc).2) (Route.reduced_sound (sound (Tilt.priced hc).2))))

def cones (n : ℕ) : List Op → Prop
  | [] => True
  | o::os => cones n os ∧ (Cone.distinct n (Cone.schedule n os o)).length ≤ 594

theorem from_cones (os : List Op) (h : cones n os) :
    Route.accepts (score (stepTest n) n 735 707) 835 os := by
  induction os with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨ih h.1,(min_le_right _ _).trans ?_⟩
    have hl := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le_sub_right h.2 587)
    have hh : Route.reduced n (cost n) os o ≤ 128 := hl
    change min _ _ + 707 ≤ _
    exact Nat.add_le_add (le_trans (min_le_right _ _) hh) le_rfl

theorem each (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
    (os : List Op) (h : cones n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤
      os.length * (1/2^40) :=
  Verified.outputs bits rows t (by decide) (by decide) Tilt.check66 _
    (scored _ valid Tilt.check66) 835 (by decide) os (from_cones _ h)

def check (f : Star.TestStep) (n c a : ℕ) (os : List Op) (q : ℕ) := decide
  (amount a os.length ≤ q ∨
    Route.accepts (score f n c a) 4095 os ∧ Verified.amount (score f n c a) os ≤ q)

theorem compact (f : Star.TestStep) (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
    (hf : Star.valid n f) (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (q : ℕ) (h : check f n c a (Cone.distinct n os) q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (q:ℝ)/2^79 := by
  rcases of_decide_eq_true h with hm|⟨hh,hm⟩
  · exact (rounded bits rows t h₀ hd (Tilt.priced hc).2 os).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num))
  refine (measureReal_mono ?_).trans
    ((Verified.sum_bound bits rows t _ h₀ hd hc (scored f hf hc) 4095 (by decide) _ hh).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num)))
  exact fun v h => Tilt.missed bits t h₀ _ v (Tilt.compact bits t h₀ os v h)
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
