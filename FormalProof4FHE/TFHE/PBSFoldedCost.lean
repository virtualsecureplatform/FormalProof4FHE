module
public import FormalProof4FHE.TFHE.PBSFoldedRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
open RMS (total gap outputCost billed total_nonneg)
def overhead (g : ℕ) : ℚ :=
  1/2^896 + (1/2^630 + g * (1/2^79) +
    (1/2^80 + 209/28 * (2^40 * (181/209)^(5516-(g-1)))))

theorem real_cost (g : ℕ) :
    (overhead g:ℝ) = 1/2^896 + (Precise.initial g + risk g) := by
  unfold overhead Precise.initial risk price
  push_cast
  rfl

theorem mono {g h : ℕ} (hu : g ≤ h) : overhead g ≤ overhead h := by
  rw [←Rat.cast_le (K := ℝ),real_cost,real_cost]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity))) (risk_mono hu))

/-- Check the entire circuit budget in exact rational arithmetic. -/
def within (q : Dyadic.Rate) (r d k m : ℕ) (b : ℚ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ r ≤ 222 ∧ m ≤ 5517 ∧
    k*logTwoUpper ≤ RMS.gap q r d ∧ overhead m + m * outputCost q r d k ≤ b)

variable {q : Dyadic.Rate} {r g d k m n : ℕ} {b : ℚ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem certified (hc : within q r d k m b) (os : List Op) (hl : Fiber.linked os)
    (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  obtain ⟨h₀,hd,hr,hn,hu,hb⟩ := of_decide_eq_true hc
  refine (RMS.joint q r bits rows t hr h₀ hd os _
    (interrupted_bound bits rows t os hl (hg.trans hn))).trans ?_
  rw [← add_assoc,←real_cost]
  have he := (Rat.cast_le (K := ℝ)).mpr hb
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at he
  exact (add_le_add (Rat.cast_le.mpr (mono hg)) (mul_le_mul (Nat.cast_le.mpr hg)
    (billed q r d k hu) (total_nonneg q r d) (by positivity))).trans he
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
