module
public import FormalProof4FHE.TFHE.PBSAngleCountLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Margin (Quote usage)
set_option exponentiation.threshold 8192
variable {n d g l m z : ℕ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

def overhead (g : ℕ) : ℚ :=
  1/2^896 + (1/2^630 + g * (1/2^79) +
    (1/2^80 + discount * (209/28 * (2^40 * (181/209)^(5516-(g-1))))))

theorem real_cost (g : ℕ) :
    (overhead g:ℝ) = 1/2^896 + (Precise.initial g + reserve g) := by
  unfold overhead Precise.initial reserve Leaf.balance Parity.charge Folded.price
  push_cast
  rfl

theorem mono {g h : ℕ} (hu : g ≤ h) : overhead g ≤ overhead h := by
  rw [←Rat.cast_le (K := ℝ),real_cost,real_cost]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity))) (growing hu))

def bill (m : ℕ) := overhead m + m * usage Q

def fits (m : ℕ) (b : ℚ) :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ m ≤ 5517 ∧ bill Q m ≤ b)

theorem linked (os : List Op) (hl : Fiber.linked os)
    (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : m ≤ 5517) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (bill Q m : ℝ) := by
  refine (Margin.general Q bits laws t h₀ hd os
    (interrupted_bound bits laws t os hl (hg.trans hc))).trans ?_
  rw [← real_cost,bill,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact add_le_add (Rat.cast_le.mpr (mono hg))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Rat.cast_nonneg.mpr (Margin.usage_nonneg Q)))

theorem enough_link {b : ℚ} (h : fits Q m b) (os : List Op) (hl : Fiber.linked os)
    (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  obtain ⟨h₀,hd,hc,he⟩ := of_decide_eq_true h
  exact (linked Q bits laws t os hl h₀ hd hc hg).trans (Rat.cast_le.mpr he)

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
