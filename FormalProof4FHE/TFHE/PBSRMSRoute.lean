module
public import FormalProof4FHE.TFHE.PBSRMSScope
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
/-- Hints only. Both the exponent and the final budget are verified
by exact rational arithmetic at the requested denominator. -/
def profile : ℕ → Dyadic.Rate × ℕ
  | 69 => (use69,72)
  | 70 => (use70,70)
  | 71 => (use71,68)
  | 72 => (use72,66)
  | 73 => (use73,64)
  | 74 => (use74,62)
  | 75 => (use75,60)
  | 76 => (use76,59)
  | _ => (use67,77)

def power (d : ℕ) : ℕ :=
  let q := gap (profile d).1 (profile d).2 d / logTwoUpper
  q.num.toNat / q.den

def affordable (d m : ℕ) (Q : ℚ) : Bool :=
  withinBudget (profile d).1 (profile d).2 d (power d) m Q

def passes (n d B : ℕ) (os : List Op) : Bool :=
  let g := (Cone.distinct n os).length
  let Q := Verifier.charge B
  (affordable d os.length Q && decide (os.length ≤ 960 ∨ Fiber.linked os)) ||
    (decide (g ≤ 960) && affordable d g Q) ||
    (decide (55 ≤ d ∧ d ≤ 76 ∧ os.length ≤ B) && decide (Grouped.fits n os))

theorem shrink {d : ℕ} (hd : 55 ≤ d) (he : d ≤ 76) (s : Setup stock) (u : Cipher) (b : Bool)
    (h : Tilt.wordOK 76 s u b) : Tilt.wordOK d s u b :=
  (Tilt.word_iff hd _ _ _).mpr (Radius.shrink (by omega) he ((Tilt.word_iff (by decide) _ _ _).mp h))

variable {n d B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem passes_sound (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  have hq : (Verifier.charge B:ℝ) = (B:ℝ)/2^40 := by unfold Verifier.charge;push_cast;rfl
  simp only [passes,affordable,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (⟨hc,hl⟩|⟨hg,hc⟩)|⟨hb,hg⟩
  · rcases of_decide_eq_true hl with hm|hs
    · exact (grouped bits rows t hc os ((Chronology.size n os).trans hm) (Chronology.size n os)).trans_eq hq
    exact (certified bits rows t hc os (.inl hs) le_rfl).trans_eq hq
  · exact (grouped bits rows t hc os (of_decide_eq_true hg) le_rfl).trans_eq hq
  obtain ⟨hd,he,hl⟩ := of_decide_eq_true hb
  refine (measureReal_mono ?_).trans ((each bits rows t os (of_decide_eq_true hg)).trans ?_)
  · rintro v ⟨i,hi,hv⟩
    exact ⟨i,hi,fun hr => hv (shrink hd he _ _ _ hr)⟩
  rw [mul_one_div]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
