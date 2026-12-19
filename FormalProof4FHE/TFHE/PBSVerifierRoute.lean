module
public import FormalProof4FHE.TFHE.PBSGroupedWide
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
  let g := (Cone.distinct n os).length
  (Precise.check true d k os.length q && decide (os.length ≤ 960 ∨ Fiber.linked os)) ||
    Precise.check false d k os.length q ||
    (decide (g ≤ 960) && Precise.check true d k g q) ||
    Precise.check false d k g q ||
    (decide (55 ≤ d ∧ d ≤ 72 ∧ os.length ≤ B) && decide (Grouped.fits n os ∨ Precise.cones n os))

theorem shrink {d : ℕ} (hd : 55 ≤ d) (he : d ≤ 72) (s : Setup stock) (u : Cipher) (b : Bool)
    (h : Tilt.wordOK 72 s u b) : Tilt.wordOK d s u b :=
  (Tilt.word_iff hd _ _ _).mpr (Radius.shrink (by omega) he ((Tilt.word_iff (by decide) _ _ _).mp h))

variable {n d B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem price (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  have hq : (charge B:ℝ) = (B:ℝ)/2^40 := by unfold charge;push_cast;rfl
  simp only [passes,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (((⟨hc,hl⟩|hc)|⟨hg,hc⟩)|hc)|⟨hb,hg⟩
  · rcases of_decide_eq_true hl with hm|hs
    · exact (Grouped.certified bits rows t hc hm os (Chronology.size n os)).trans_eq hq
    exact (Precise.certified_link bits rows t hc os hs le_rfl).trans_eq hq
  · exact (Precise.certified bits rows t hc os (Chronology.size n os)).trans_eq hq
  · exact (Grouped.certified bits rows t hc (of_decide_eq_true hg) os le_rfl).trans_eq hq
  · exact (Precise.certified bits rows t hc os le_rfl).trans_eq hq
  obtain ⟨hd,he,hl⟩ := of_decide_eq_true hb
  have heach : (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) := by
    rcases of_decide_eq_true hg with hf|hp
    · exact (Grouped.each bits rows t os hf).trans (mul_le_mul_of_nonneg_left
        (by norm_num) (by positivity))
    exact Precise.each bits rows t os hp
  refine (measureReal_mono ?_).trans (heach.trans ?_)
  · rintro v ⟨i,hi,hv⟩
    exact ⟨i,hi,fun hr => hv (shrink hd he _ _ _ hr)⟩
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
end Circuit.Verifier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
