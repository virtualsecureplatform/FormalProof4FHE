module
public import FormalProof4FHE.TFHE.PBSSlopeScope
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def passes (n d B : ℕ) (os : List Op) : Bool :=
  let Q := Verifier.charge B
  let m := (Cone.distinct n os).length
  (decide (os.length ≤ 1356) && RMS.affordable d os.length Q) ||
    (decide (Fiber.linked os) && Folded.fits d os.length Q) ||
    (decide (m ≤ 1356) && RMS.affordable d m Q) ||
    (decide (55 ≤ d ∧ d ≤ 76 ∧ os.length ≤ B) && decide (fits n os))

variable {n d B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem passes_sound (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  have hq : (Verifier.charge B:ℝ) = (B:ℝ)/2^40 := by unfold Verifier.charge;push_cast;rfl
  simp only [passes,RMS.affordable,Folded.fits,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ((⟨hg,hc⟩|⟨hl,hc⟩)|⟨hg,hc⟩)|⟨hb,hg⟩
  · exact (grouped bits rows t hc os ((Chronology.size n os).trans (of_decide_eq_true hg))
      (Chronology.size n os)).trans_eq hq
  · exact (Folded.certified bits rows t hc os (of_decide_eq_true hl) le_rfl).trans_eq hq
  · exact (grouped bits rows t hc os (of_decide_eq_true hg) le_rfl).trans_eq hq
  obtain ⟨hd,he,hl⟩ := of_decide_eq_true hb
  refine (measureReal_mono ?_).trans ((each bits rows t os (of_decide_eq_true hg)).trans ?_)
  · rintro v ⟨i,hi,hv⟩
    exact ⟨i,hi,fun hr => hv (RMS.shrink hd he _ _ _ hr)⟩
  rw [mul_one_div]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
