module
public import FormalProof4FHE.TFHE.PBSMarginBill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
variable {n d m : ℕ} (Q : Quote d) (bits : Fin (n+1) → Bool)
  (laws : RowLaws stock) (t : Twiddles)

def fits (linked : Bool) (g : ℕ) (b : ℚ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ if linked then
    g ≤ 5517 ∧ Folded.overhead g + g * usage Q ≤ b
    else g ≤ 1356 ∧ base Q g ≤ b)

theorem enough {b : ℚ} (h : fits Q false m b) (os : List Op)
    (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  have hp := of_decide_eq_true h
  simp only [Bool.false_eq_true,ite_false] at hp
  exact (grouped Q bits laws t hp.1 hp.2.1 os hp.2.2.1 hg).trans (Rat.cast_le.mpr hp.2.2.2)

theorem enough_link {b : ℚ} (h : fits Q true m b) (os : List Op)
    (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  have hp := of_decide_eq_true h
  simp only [ite_true] at hp
  exact (linked Q bits laws t hp.1 hp.2.1 os hl hp.2.2.1 hg).trans (Rat.cast_le.mpr hp.2.2.2)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
