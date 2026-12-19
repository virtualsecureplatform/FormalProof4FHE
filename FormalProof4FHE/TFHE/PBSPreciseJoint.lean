module
public import FormalProof4FHE.TFHE.PBSPreciseAny
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) (b : ℝ)
    (hb : (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      initial os.length + b + os.length * total 36 d := by
  have hh := (measureReal_union_le _ _).trans (add_le_add hb (paid_any bits rows t d os))
  rw [add_assoc]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (base_bound rows os) hh))
  exact fun v hv => or_iff_not_imp_left.mpr fun hu => or_iff_not_imp_left.mpr fun hp =>
    split_missed bits t h₀ hd os v (Tilt.missed bits t h₀ os v hv) hu hp

theorem linked (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op)
    (h : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      initial os.length + os.length * (1/2^57) + os.length * total 36 d :=
  joint bits rows t h₀ hd os _ (Pivot.interrupted_bound bits rows t os h hn)

theorem fixed_circuit (h₀ : 55 ≤ d) (hd : d ≤ 256) (os : List Op) :
    let g := (Cone.distinct n os).length
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      initial g + (2^g-1)/2^637 + g * total 36 d := by
  have hb := Chronology.rank_bound bits rows t _ (Chronology.distinct n os)
  refine (measureReal_mono ?_).trans (joint bits rows t h₀ hd _ _ ((measureReal_mono ?_).trans hb))
  · exact fun v hv => Tilt.compact bits t h₀ os v hv
  exact fun v hv hi => hv (Mirror.shifts t _ _ _ _ hi)
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
