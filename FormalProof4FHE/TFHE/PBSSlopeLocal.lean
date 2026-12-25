module
public import FormalProof4FHE.TFHE.PBSSlopeJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem local76 (os : List Op) (o : Op) (h : (Cone.distinct n (o::os)).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 76 bits t os o)) ≤ 438/2^50 := by
  obtain ⟨ps,p,hp,hl,he⟩ := Chronology.reduce n 76 os o
  have hg := hl.trans h
  have hb := (rank_bound bits rows t (p::ps) hp hg).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hg) (by positivity))
  have hu := (measureReal_mono (s₁ := Set.ofPred (Signed.interrupted bits t (p::ps)))
    (fun v hv =>
    show Fiber.broke bits t (p::ps) v from fun hi => hv (Mirror.shifts t _ _ _ _ hi))).trans hb
  exact (measureReal_mono (fun v hv => he bits t v hv)).trans
    ((RMS.via_shift bits rows t ps p hu).trans (by norm_num))
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
