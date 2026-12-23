module
public import FormalProof4FHE.TFHE.PBSAcceptChain
public import FormalProof4FHE.TFHE.PBSStrataMono
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Accept
open Double Triple.Dormant
variable {n d m B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- Look for a certificate using the raw count or the count after
caching, with a separate check for the more precise eight-term sum. -/
def whole (d m B : ℕ) : Bool :=
  decide (42 ≤ d ∧ d ≤ 79 ∧ m ≤ 2506 ∧ m ≤ B) ||
  (decide (42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧ 55 ≤ (Compensated.request d).1 ∧ m ≤ 2529) &&
    decide (Strata.cost (Compensated.request d).2 m ≤ Verifier.charge B)) ||
  (decide (42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧ 55 ≤ (Compensated.request d).1 ∧ m ≤ 2534) &&
    decide (Narrow.cost (Compensated.request d).2 m ≤ Verifier.charge B))

theorem whole_sound (os : List Op) (hg : (Cone.distinct n os).length ≤ m) (h : whole d m B) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (Verifier.charge B:ℝ) := by
  simp only [whole,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
  rcases h with (⟨hl,hd,hm,hb⟩|⟨⟨hl,hr,hd,hm⟩,hb⟩)|⟨⟨hl,hr,hd,hm⟩,hb⟩
  · refine (measureReal_mono (Margin.shrink bits t hl hd os)).trans
      ((Strata.per79 bits t rows os (hg.trans hm)).trans ?_)
    rw [mul_one_div,Verifier.charge,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hg.trans hb)) (by positivity)
  · exact (measureReal_mono (Margin.shrink bits t hl hr os)).trans
      ((Strata.distinct _ bits t rows os hd hg hm).trans (Rat.cast_le.mpr hb))
  exact (measureReal_mono (Margin.shrink bits t hl hr os)).trans
    ((Narrow.distinct _ bits t rows os hd hg hm).trans (Rat.cast_le.mpr hb))

def consecutive : List Op → Bool
  | [] => true
  | [_] => true
  | o::p::ps => decide (o.1 = 0 ∨ o.2 = 0) && consecutive (p::ps)

theorem consecutive_iff (os : List Op) : consecutive os ↔ Fiber.linked os := by
  induction os with
  | nil => simp [consecutive,Fiber.linked]
  | cons o ps ih =>
    cases ps with
    | nil => simp [consecutive,Fiber.linked]
    | cons p qs =>
      rw [consecutive,Bool.and_eq_true,decide_eq_true_eq,Fiber.linked,ih,Fiber.readsLast]
      simp only [List.cons_ne_nil,false_or]
end Circuit.Accept
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
