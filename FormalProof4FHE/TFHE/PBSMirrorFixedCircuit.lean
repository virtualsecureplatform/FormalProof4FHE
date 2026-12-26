module
public import FormalProof4FHE.TFHE.PBSMirrorJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem shifts (s : Setup stock) (input : ℕ → Cipher) (w : Sample) (os : List Op)
    (h : History.independent (prior s t input w os)) : Signed.clear t s input w os := by
  induction os with
  | nil => trivial
  | cons o os ih =>
    rw [prior,History.independent] at h
    exact ⟨Stride.of_free _ h.1,ih h.2⟩

theorem fixed_circuit (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) :
    let g := (Cone.distinct n os).length
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      Profile.start g + (2^g-1)/2^637 + g * total 45 d := by
  have hb := Chronology.rank_bound bits rows t _ (Chronology.distinct n os)
  refine (measureReal_mono ?_).trans (joint bits rows t h₀ hd _ _ ((measureReal_mono ?_).trans hb))
  · exact fun v hv => Tilt.compact bits t h₀ os v hv
  exact fun v hv hi => hv (shifts t _ _ _ _ hi)
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
