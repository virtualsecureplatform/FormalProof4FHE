module
public import FormalProof4FHE.TFHE.PBSParityInitial
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

set_option exponentiation.threshold 8192

def bill (m : ℕ) : ℚ := 181/28 * (209/28 * (2^40 * (181/209)^(5516-m)))

theorem bill_eq (m : ℕ) : (bill m:ℝ) = reserve m := by
  unfold bill reserve charge Folded.price
  push_cast
  rfl

def fits (m p q : ℕ) :=
  decide (m ≤ 5516 ∧ bill m ≤ 1/2^p-1/2^q)

/-- The first instruction cannot have two computed inputs. Charge the
whole correction to the slack from this one instruction. -/
theorem each {p q m : ℕ} (H : Hybrid.Budget d p q) (h : fits m p q)
    (hl : Fiber.linked os) (hn : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^p) := by
  by_cases he : os = []
  · subst os
    have hz : Set.ofPred (Tilt.failure bits t d []) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun v h => ?_
      obtain ⟨i,hi,_⟩ := h
      exact Nat.not_lt_zero _ hi
    rw [hz,measureReal_empty]
    simp
  obtain ⟨hm,hh⟩ := of_decide_eq_true h
  have hb := (Rat.cast_le (K := ℝ)).mpr hh
  rw [bill_eq] at hb
  push_cast at hb
  refine (circuit t d bits rows os H hl (hn.trans hm)).trans ?_
  rw [add_comm]
  exact (add_le_add le_rfl ((reserve_mono hn).trans hb)).trans (credit H.finer os he)

theorem joint {p q m e : ℕ} (H : Hybrid.Budget d p q) (h : fits m p q)
    (hc : (m:ℚ)*(1/2^p) ≤ 1/2^e) (hl : Fiber.linked os) (hn : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ 1/2^e := by
  have hb := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hb
  exact (each t d bits rows os H h hl hn).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans hb)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
