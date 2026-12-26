module
public import FormalProof4FHE.TFHE.PBSCompensatedExamples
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
open Margin (via_shift usage)
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem local86 (os : List Op) (o : Op) (h : (Cone.distinct n (o::os)).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 86 bits t os o)) ≤ 925/2^50 := by
  obtain ⟨L⟩ := at86.certified
  have hL : (at86.price:ℝ) = 58485/2^56 := by change (((58485/2^56:ℚ)):ℝ) = _;norm_num
  obtain ⟨ps,p,hp,hl,he⟩ := Chronology.reduce n 86 os o
  have hg := hl.trans h
  have hb := (Slope.rank_bound bits rows t (p::ps) hp hg).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hg) (by positivity))
  have hu := (measureReal_mono (s₁ := Set.ofPred (Signed.interrupted bits t (p::ps)))
    (fun v hv =>
    show Fiber.broke bits t (p::ps) v from fun hi => hv (Mirror.shifts t _ _ _ _ hi))).trans hb
  exact (measureReal_mono (fun v hv => he bits t v hv)).trans
    ((via_shift L bits rows t ps p hu).trans (by rw [hL];norm_num))

set_option maxRecDepth 8000 in
theorem local_chain86 (os : List Op) (o : Op) (h : Fiber.linked (o::os))
    (hn : (o::os).length ≤ 5102) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 86 bits t os o)) ≤ 1/2^40 := by
  obtain ⟨L⟩ := at86.certified
  have he : Folded.overhead 5102 + usage at86 ≤ 1/2^40 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr he
  rw [Rat.cast_add,Folded.real_cost,usage] at hc
  push_cast at hc
  have hr := (Folded.interrupted_bound bits rows t _ h (hn.trans (by decide))).trans (Folded.risk_mono hn)
  refine (via_shift L bits rows t os o hr).trans (le_trans ?_ hc)
  simp only [Precise.initial,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (le_add_of_nonneg_left (by positivity)))
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
