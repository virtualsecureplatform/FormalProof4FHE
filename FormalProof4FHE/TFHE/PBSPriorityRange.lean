module
public import FormalProof4FHE.TFHE.PBSPriorityExpense
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Margin (Quote usage)
open AngleCount (discount)
set_option exponentiation.threshold 8192
variable {n d k l m g a z : ℕ} {b : ℚ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

theorem link (h₀ : 55 ≤ d) (hd : d ≤ 256) (h : enough k l m b)
    (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (b + os.length * usage Q : ℚ) := by
  obtain ⟨hk,hm,hu,_⟩ := of_decide_eq_true h
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact (Margin.general Q bits laws t h₀ hd os
    (linked_bound k bits laws t hk hm hu os hl)).trans (add_le_add (numeric h hg) le_rfl)

def fits (k l m : ℕ) (b : ℚ) :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ enough k l m (b - m * usage Q) = true)

theorem certified (h : fits Q k l m b) (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  obtain ⟨h₀,hd,hc⟩ := of_decide_eq_true h
  refine (link Q bits laws t h₀ hd hc os hl hg).trans (Rat.cast_le.mpr ?_)
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Margin.usage_nonneg Q))) ?_
  rw [sub_add_cancel]

theorem interval (hc : AngleCount.enough_range Q 1 a z)
    (hs : enough k l m ((a+1 : ℕ) * (1/2^z - usage Q))) (os : List Op)
    (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  obtain ⟨h₀,hd,_,hf,_⟩ := of_decide_eq_true hc
  by_cases he : os.length = 0
  · rw [Margin.nil bits laws t h₀ _ he,he,Nat.cast_zero,zero_mul]
  by_cases ha : os.length ≤ a
  · have hp := AngleCount.enough_link Q bits laws t (AngleCount.cover Q hc (by omega) ha) os hl le_rfl
    push_cast at hp
    exact hp
  have hp := link Q bits laws t h₀ hd hs os hl hg
  have hm := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show a+1 ≤ os.length by omega) : ((a+1:ℕ):ℚ) ≤ os.length) (sub_nonneg.mpr hf)
  rw [mul_sub (os.length:ℚ)] at hm
  have hv := hp.trans (Rat.cast_le.mpr (le_sub_iff_add_le.mp hm))
  push_cast at hv
  exact hv
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
