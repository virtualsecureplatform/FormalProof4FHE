module
public import FormalProof4FHE.TFHE.PBSCompensatedOffers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def passes (n d B : ℕ) (os : List Op) : Bool :=
  let Q := Verifier.charge B
  let m := (Cone.distinct n os).length
  offer d false os.length Q ||
    (decide (Fiber.linked os) && offer d true os.length Q) ||
    offer d false m Q ||
    (decide (42 ≤ d ∧ d ≤ 86 ∧ os.length ≤ B) && decide (Slope.fits n os))

variable {n d B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem passes_sound (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  have hq : (Verifier.charge B:ℝ) = (B:ℝ)/2^40 := by unfold Verifier.charge;push_cast;rfl
  simp only [passes,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ((hc|⟨hl,hc⟩)|hc)|⟨hb,hg⟩
  · exact (offer_sound bits rows t hc os (Chronology.size n os)).trans_eq hq
  · exact (offer_link bits rows t hc os (of_decide_eq_true hl) le_rfl).trans_eq hq
  · exact (offer_sound bits rows t hc os le_rfl).trans_eq hq
  obtain ⟨hd,he,hl⟩ := of_decide_eq_true hb
  refine (measureReal_mono (Margin.shrink bits t hd he os)).trans
    ((each bits rows t os (of_decide_eq_true hg)).trans ?_)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
