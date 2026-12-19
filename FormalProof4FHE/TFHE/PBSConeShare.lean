module
public import FormalProof4FHE.TFHE.PBSConeCompress
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (v : Batch (n+1))

theorem reused (r : Slice) (p : Op) (h : ¬ Layer.missed bits t v (includeGate r p).code) :
    ¬ Layer.missed bits t v r.code ∧ Layer.accurate bits t v r.code (r.index p.1) ∧
    Layer.accurate bits t v r.code (r.index p.2) ∧
    Layer.accurate bits t v (includeGate r p).code ((includeGate r p).index 0) := by
  rw [includeGate] at h ⊢
  split at h
  next i hi =>
    exact ⟨h,hit bits t v r.code (rename r p) i hi h⟩
  next =>
    exact ok_step bits t v r.code (rename r p) h

/-- Every actual output and every actual operand read is checked even
when multiple indices are represented by a single computation. -/
theorem transfer (os : List Op) (h : Layer.missed bits t v os) :
    Layer.missed bits t v (distinct n os) := by
  revert h
  contrapose
  induction os with
  | nil => exact id
  | cons o os ih =>
    intro hg
    obtain ⟨hp,hl,hr,ho⟩ := reused bits t v (compress n os) o hg
    rw [Layer.missed]
    exact not_or.mpr ⟨ih hp,not_or.mpr ⟨not_not.mpr ((accurate_eq bits t v os o.1).mp hl),
      not_or.mpr ⟨not_not.mpr ((accurate_eq bits t v os o.2).mp hr),
        not_not.mpr ((accurate_eq bits t v (o::os) 0).mp ho)⟩⟩⟩

variable (rows : RowLaws stock)

theorem charge_once (os : List Op) (h : accepts n 847 (distinct n os)) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      1/2^44 + 1/2^630 + (distinct n os).length * (1/2^79) + (total n (distinct n os):ℝ)/2^50 :=
  (measureReal_mono fun v hv => transfer bits t v os hv).trans (joint bits rows t _ le_rfl _ h)

theorem repeated40 (os : List Op) (h : accepts n 847 (distinct n os))
    (hn : total n (distinct n os) ≤ 959) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ 1/2^40 :=
  (measureReal_mono fun v hv => transfer bits t v os hv).trans (whole bits rows t _ le_rfl _ h hn)

theorem repeated43 (os : List Op) (h : Slide.check n (distinct n os))
    (hn : (distinct n os).length ≤ 847) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      (distinct n os).length * (1/2^43) :=
  (measureReal_mono fun v hv => transfer bits t v os hv).trans (Slide.used43 bits rows t _ h hn)

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
