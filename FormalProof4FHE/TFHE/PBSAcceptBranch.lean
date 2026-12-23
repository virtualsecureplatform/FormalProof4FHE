module
public import FormalProof4FHE.TFHE.PBSAcceptPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Accept
open Double Triple.Dormant

def branches : List Op → ℕ
  | [] => 0
  | o::ps => if o.1 = 0 ∨ o.2 = 0 then branches ps else ps.length+1

theorem decompose (os : List Op) :
    ∃ xs ys, os = xs ++ ys ∧ Frontier.continues xs ∧ ys.length = branches os := by
  induction os with
  | nil => exact ⟨[],[],rfl,trivial,rfl⟩
  | cons o ps ih =>
    rw [branches]
    split
    next h =>
      obtain ⟨xs,ys,he,hx,hy⟩ := ih
      exact ⟨o::xs,ys,by rw [he];rfl,⟨h,hx⟩,hy⟩
    exact ⟨[],o::ps,rfl,trivial,rfl⟩

/-- Solve the strict move inequality for the exponent with nine
vertices. Both the parameters and the resulting budget are checked. -/
def exponent (k : ℕ) := (44279-20*k)/72
def cutoff (k : ℕ) := 2639-4*exponent k

/-- Use the exact squared ratio required by the stall estimate.
The logarithm only proposes a height and has no soundness role. -/
def adaptive (d k m B : ℕ) : Bool :=
  let l := if B ≤ 100 then 5100 else 5150
  let num := (l-2662+7)^2
  let den := (l-2662-k-1)^2
  let j := m-2735-Nat.log2 (3*num/(2*den))
  Opening.fits (Compensated.request d).2 k (cutoff k) (exponent k) 9 j l m
      ((num:ℚ)/den) (Verifier.charge B) ||
    Ramp.fits (Compensated.request d).2 k (cutoff k) (exponent k) 9 j l m (Verifier.charge B)

def supports (d k m B : ℕ) : Bool :=
  let v := Compensated.request d
  decide (42 ≤ d ∧ d ≤ v.1 ∧ 55 ≤ v.1 ∧ v.1 ≤ 256 ∧ m ≤ 5517) &&
    Bands.fits k (cutoff k) (exponent k) 9 &&
    (decide (Bands.bill v.2 (cutoff k) (exponent k) m ≤ Verifier.charge B) || adaptive d k m B)

variable {n d m B : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem prefix_ok (os : List Op) (hg : (Cone.distinct n os).length ≤ m)
    (h : supports d (max 1 (branches os)) m B) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (Verifier.charge B:ℝ) := by
  obtain ⟨xs,ys,rfl,ht,hy⟩ := decompose os
  simp only [supports,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,←hy] at h
  obtain ⟨⟨⟨hl,hr,h₀,hi,hm⟩,hc⟩,hb⟩ := h
  rcases hb with hb|hb
  case inr =>
    have hroute := Cascade.extend (max 1 ys.length) ys xs (le_max_right _ _) ht
    refine (measureReal_mono (Margin.shrink bits t hl hr _)).trans ?_
    simp only [adaptive,Bool.or_eq_true] at hb
    rcases hb with hb|hb
    · exact Opening.certified bits rows t (Compensated.request d).2 hb _ hroute hg
    exact Ramp.certified bits rows t (Compensated.request d).2 hb _ hroute hg
  have he := Bands.bound bits t rows _ (Compensated.request d).2 h₀ hi (Chronology.distinct n (xs++ys))
    (Bands.cache n ys xs ht (le_max_right 1 _)) hc (hg.trans hm)
  refine (measureReal_mono (Margin.shrink bits t hl hr _)).trans
    ((measureReal_mono (Profile.compact bits t (show 42 ≤ _ from hl.trans hr) _)).trans
      (he.trans (Rat.cast_le.mpr (le_trans ?_ hb))))
  exact add_le_add le_rfl (add_le_add (AngleCount.mono hg)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Margin.usage_nonneg (Compensated.request d).2)))

def branch (d B : ℕ) (os : List Op) := supports d (max 1 (branches os)) os.length B

theorem branch_sound (os : List Op) (h : branch d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (Verifier.charge B:ℝ) :=
  prefix_ok bits rows t os (Chronology.size _ _) h
end Circuit.Accept
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
