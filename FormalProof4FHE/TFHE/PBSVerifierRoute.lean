module
public import FormalProof4FHE.TFHE.PBSPreciseWide
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verifier
open Triple.Dormant
/-- Choose the lower exponential polynomial near the desired argument.
The verifier checks the residual and the bound for this k. -/
def power (d : ℕ) : ℕ :=
  let q := Precise.gap d / logTwoUpper
  q.num.toNat / q.den

def charge (B : ℕ) := (B:ℚ) / 2^40

def passes (n d B : ℕ) (os : List Op) : Bool :=
  let k := power d
  let q := charge B
  Precise.check false d k os.length q ||
    (Precise.check true d k os.length q && decide (Fiber.linked os)) ||
    Precise.check false d k (Cone.distinct n os).length q ||
    (decide (55 ≤ d ∧ d ≤ 72 ∧ os.length ≤ B) && decide (Precise.cones n os))

theorem shrink {d : ℕ} (hd : 55 ≤ d) (he : d ≤ 72) (s : Setup stock) (u : Cipher) (b : Bool)
    (h : Tilt.wordOK 72 s u b) : Tilt.wordOK d s u b :=
  (Tilt.word_iff hd _ _ _).mpr (Radius.shrink (by omega) he ((Tilt.word_iff (by decide) _ _ _).mp h))

variable {n d B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem price (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  have hq : (charge B:ℝ) = (B:ℝ)/2^40 := by unfold charge;push_cast;rfl
  simp only [passes,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ((hc|⟨hc,hl⟩)|hc)|⟨hb,hg⟩
  · exact (Precise.certified bits rows t hc os (Chronology.size n os)).trans_eq hq
  · exact (Precise.certified_link bits rows t hc os (of_decide_eq_true hl) le_rfl).trans_eq hq
  · exact (Precise.certified bits rows t hc os le_rfl).trans_eq hq
  obtain ⟨hd,he,hl⟩ := of_decide_eq_true hb
  refine (measureReal_mono ?_).trans ((Precise.each bits rows t os (of_decide_eq_true hg)).trans ?_)
  · rintro v ⟨i,hi,hv⟩
    exact ⟨i,hi,fun hr => hv (shrink hd he _ _ _ hr)⟩
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
end Circuit.Verifier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
