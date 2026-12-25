module
public import FormalProof4FHE.TFHE.PBSStarLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- Any decidable criterion for a first loss costing at most 2⁻⁵⁰
may be combined with the primary-pair test. -/
abbrev TestStep := List Op → Op → Bool
def valid (n : ℕ) (f : TestStep) := ∀ (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Twiddles)
    (os : List Op) (o : Op), f os o →
    (stockLaw r (n+1)).real (Set.ofPred (Slide.loss b t os o)) ≤ 1/2^50

def step (n : ℕ) : TestStep := fun os o =>
  decide (os.length ≤ 846 ∧ Slide.step n os o ∨ accepts n os o)

theorem step_valid : valid n (step n) := by
  intro b r t os o h
  rcases of_decide_eq_true h with ⟨hn,hs⟩|h
  · exact Slide.step_bound b r t os o hs hn
  exact Star.step_bound os o b t r h

variable (f : TestStep)
def tally (n : ℕ) : List Op → ℕ
  | [] => 0
  | o::os =>
    if os.length ≤ 1093 ∧ front n (o::os) then 1
    else if f os o then tally n os + 1
    else 4096

theorem rank_bound (hv : valid n f) (os : List Op) (h : tally f n os < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (broke bits t os)) ≤ (tally f n os:ℝ)/2^50 := by
  induction os with
  | nil => simpa only [tally,List.length_nil,Nat.cast_zero,zero_mul,zero_div] using
      (Fiber.rank_bound bits rows t [] trivial (by decide))
  | cons o os ih =>
    rw [tally] at h ⊢
    split at h
    next hf =>
      simp only [hf,true_and,↓reduceIte,Nat.cast_one]
      exact front_bound bits rows t _ hf.2 (Nat.succ_le_succ hf.1)
    next hf =>
      simp only [hf,↓reduceIte]
      split at h
      next hu =>
        simp only [hu,↓reduceIte,Nat.cast_succ,add_div]
        refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
          (ih (by omega)) (hv bits rows t os o hu)))
        exact fun v hv => failed_step bits t os o v hv
      omega


end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
