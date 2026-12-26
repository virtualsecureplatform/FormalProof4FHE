module
public import FormalProof4FHE.TFHE.PBSTaperJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ramp
open Double Triple.Dormant Fiber Cascade
open Opening (early profile cached)
open Chronology (graph)
variable {n a b e j k d l m : ℕ} {u : ℚ}
variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun os => Measure.real P (Set.ofPred (Tilt.failure bits t d os))

variable (Q : Margin.Quote d)

def fits (a b e j k l m : ℕ) (u : ℚ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256) && Bands.fits a b e j &&
    Taper.enough a k l m (Bands.ticket b e) (u - m * Margin.usage Q)

theorem direct (h : fits Q a b e j k l m u) (os : List Op)
    (hl : route a os) (hn : (graph n os).Nodup) (hg : os.length ≤ m) :
    (F) os ≤ (u:ℝ) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₀,hd⟩,hc⟩,hr⟩ := h
  refine (Taper.routed Q bits rows t h₀ hd hr os hl hg
    (early bits rows t os hl hn hc (of_decide_eq_true hr).2.2.2.1)).trans (Rat.cast_le.mpr ?_)
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Margin.usage_nonneg Q))) ?_
  rw [sub_add_cancel]

theorem certified (h : fits Q a b e j k l m u) (os : List Op)
    (hl : route a os) (hg : (Cone.distinct n os).length ≤ m) :
    (F) os ≤ (u:ℝ) := by
  have hd : 42 ≤ d := (show 42 ≤ 55 by decide).trans
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  exact (measureReal_mono (Profile.compact bits t hd os)).trans
    (direct bits rows t Q h _ (cached os hl).1 (Chronology.distinct _ _) hg)
end Circuit.Ramp
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
