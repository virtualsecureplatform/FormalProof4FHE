module
public import FormalProof4FHE.TFHE.PBSScreenUnknown
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Screen
open Triple.Dormant
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "F" => fun b => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d b))

local notation "B" => Offset.baseline t d bits rows
local notation "C" => Offset.correction t d bits rows

/-- The remaining test only concerns circuits which have at least one
unpaid gate, after the existing cache and short-circuit checks. -/
def needed (n : ℕ) (os : List Op) :=
  Hybrid.pending n os ∧ 2539 < os.length ∧
    (Fiber.linked os → 5327 < os.length) ∧
    (Accept.branches os ≤ 2048 → 5319 < os.length) ∧ 0 < count n os

def condition (p : ℕ) :=
  ∀ os, needed n os → residual t d bits rows os ≤
    count n os * (1/2^40) - os.length * (1/2^p)

theorem reduce (hd : 42 ≤ d) (hu : d ≤ 76)
    (h : ∀ b, needed n b → (F) b ≤ b.length * (1/2^40)) :
    Hybrid.goal t d bits rows := by
  refine Hybrid.reduce t d bits rows hd (by omega) ?_
  intro b hb
  by_cases hs : b.length ≤ 2539
  · have hc := Chronology.size n b
    exact (Fringe.arbitrary bits t d rows b hd (by omega) (hc.trans hs)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  by_cases hl : Fiber.linked b ∧ b.length ≤ 5327
  · exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 82) b)).trans
      (Taper.per82 bits rows t b hl.1 hl.2)
  by_cases hs' : Accept.branches b ≤ 2048 ∧ b.length ≤ 5319
  · refine (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 84) b)).trans ?_
    obtain ⟨xs,ys,rfl,ht,hy⟩ := Accept.decompose b
    have hh := Chronology.size n (xs++ys)
    exact (Ramp.per84 bits rows t ys xs ht (hy.trans_le hs'.1) (hh.trans hs'.2)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity))
  by_cases hc : count n b = 0
  · exact known t d bits rows b hd hu hc
  exact h b ⟨hb,by omega,fun h' => lt_of_not_ge fun e => hl ⟨h',e⟩,
    fun h' => lt_of_not_ge fun e => hs' ⟨h',e⟩,by omega⟩

theorem certify {p q : ℕ} (H : Hybrid.Budget d p q) (hu : d ≤ 76)
    (h : condition t d bits rows p) :
    Hybrid.goal t d bits rows :=
  reduce t d bits rows H.low hu fun b hb =>
    sufficient t d bits rows b H hu fun _ => h b hb

theorem stock42 (h : condition t 42 bits rows 190) : Hybrid.goal t 42 bits rows :=
  certify t 42 bits rows Hybrid.budget42 (by decide) h

theorem stock44 (h : condition t 44 bits rows 184) : Hybrid.goal t 44 bits rows :=
  certify t 44 bits rows Hybrid.budget44 (by decide) h

theorem stock48 (h : condition t 48 bits rows 148) : Hybrid.goal t 48 bits rows :=
  certify t 48 bits rows Hybrid.budget48 (by decide) h

theorem exact_test (hd : 42 ≤ d) (hu : d ≤ 76) :
    Hybrid.goal t d bits rows ↔
      ∀ b, needed n b → C b ≤ b.length * (1/2^40) - B b := by
  have eq (b) : C b ≤ b.length * (1/2^40) - B b ↔
      (F) b ≤ b.length * (1/2^40) := by
    dsimp only
    rw [le_sub_iff_add_le,add_comm,Offset.exact_risk t d bits rows b hd]
  constructor
  · exact fun h b _ => (eq b).mpr ((h b).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Chronology.size n b)) (by positivity)))
  exact fun h => reduce t d bits rows hd hu fun b hb => (eq b).mp (h b hb)
end Circuit.Screen
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
