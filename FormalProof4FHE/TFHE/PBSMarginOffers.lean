module
public import FormalProof4FHE.TFHE.PBSMarginFive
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
/-- Round a request towards a certified smaller radius. The check
also verifies the comparison, so the table is only a search hint. -/
def request : ℕ → (r : ℕ) × Quote r
  | 70 => ⟨70,at70⟩
  | 71 => ⟨71,at71⟩
  | 72 => ⟨72,at72⟩
  | 73 => ⟨73,at73⟩
  | 74 => ⟨74,at74⟩
  | 75 => ⟨75,at75⟩
  | 76 => ⟨76,at76⟩
  | 77 => ⟨77,at77⟩
  | 78 => ⟨78,at78⟩
  | 79 => ⟨79,at79⟩
  | 80 => ⟨80,at80⟩
  | 81 => ⟨81,at81⟩
  | 82 => ⟨82,at82⟩
  | _ => ⟨69,at69⟩

def offer (d : ℕ) (link : Bool) (m : ℕ) (b : ℚ) :=
  decide (42 ≤ d ∧ d ≤ (request d).1) && fits (request d).2 link m b

variable {n d r m : ℕ} {b : ℚ}
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem shrink (hd : 42 ≤ d) (he : d ≤ r) (os : List Op) :
    Set.ofPred (Tilt.failure bits t d os) ⊆ Set.ofPred (Tilt.failure bits t r os) := by
  rintro v ⟨i,hi,hm⟩
  exact ⟨i,hi,fun hu => hm ((Profile.word hd _ _ _).mpr
    (Radius.shrink (by omega) he ((Profile.word (hd.trans he) _ _ _).mp hu)))⟩

theorem offer_sound (h : offer d false m b) (os : List Op)
    (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  rw [offer,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (measureReal_mono (shrink bits t h.1.1 h.1.2 os)).trans
    (enough _ bits rows t h.2 os hg)

theorem offer_link (h : offer d true m b) (os : List Op)
    (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  rw [offer,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (measureReal_mono (shrink bits t h.1.1 h.1.2 os)).trans
    (enough_link _ bits rows t h.2 os hl hg)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
