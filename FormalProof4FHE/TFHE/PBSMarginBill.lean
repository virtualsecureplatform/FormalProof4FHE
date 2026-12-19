module
public import FormalProof4FHE.TFHE.PBSMarginTable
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
variable {n d : ℕ} (Q : Quote d) (bits : Fin (n+1) → Bool)
  (laws : RowLaws stock) (t : Twiddles)

def usage : ℚ := 1/2^66 + Q.price
theorem usage_nonneg : 0 ≤ usage Q :=
  add_nonneg (by positivity) (price_nonneg _)

def overhead (g : ℕ) : ℚ :=
  1/2^896 + (1/2^630 + g * (1/2^79) + g*(1/2^57))

def base (g : ℕ) : ℚ := overhead g + g * usage Q

theorem monotone : Monotone (base Q) := by
  intro g l h
  have hu := usage_nonneg Q
  unfold base overhead
  gcongr

theorem initial (g : ℕ) : (overhead g:ℝ) =
    1/2^896 + (Precise.initial g + g*(1/2^57)) := by
  unfold overhead Precise.initial
  push_cast
  rfl

/-- The full-history term can be supplied separately from the
rotation and address estimates. -/
theorem general (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) {b : ℝ}
    (hb : (stockLaw laws (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤ b) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      1/2^896 + (Precise.initial os.length + b) + os.length * (usage Q:ℝ) := by
  obtain ⟨L⟩ := Q.certified
  rw [add_assoc,usage,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  exact joint L bits laws t h₀ hd os _ hb

theorem linked (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (hl : Fiber.linked os)
    {m : ℕ} (hc : m ≤ 5517) (hg : os.length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      ((Folded.overhead m + m * usage Q : ℚ):ℝ) := by
  refine (general Q bits laws t h₀ hd os
    (Folded.interrupted_bound bits laws t os hl (hg.trans hc))).trans ?_
  rw [← Folded.real_cost,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact add_le_add (Rat.cast_le.mpr (Folded.mono hg))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Rat.cast_nonneg.mpr (usage_nonneg Q)))

theorem grouped (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op)
    {m : ℕ} (hc : m ≤ 1356) (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (base Q m:ℝ) := by
  refine (measureReal_mono fun v hv => Tilt.compact bits t h₀ os v hv).trans
    ((general Q bits laws t h₀ hd _ (Slope.interruption bits laws t _ (Chronology.distinct n os)
      (hg.trans hc))).trans ?_)
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).mpr (monotone Q hg))
  rw [base,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,initial]
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
