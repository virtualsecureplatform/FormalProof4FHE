module
public import FormalProof4FHE.TFHE.PBSSliceCellWidth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.SliceCell
open Double Triple.Dormant
variable (s : Setup stock) (p : Z) (u : Vector) (i : RoundIdx)
local notation "f" => read s p u i

theorem equal_iff (v w : Z) :
    f v = f w ↔ bin v = bin w ∧
      level (base s p u i (bin w)) (rest u i) (s.key i) (low v) =
      level (base s p u i (bin w)) (rest u i) (s.key i) (low w) := by
  simpa only [restore] using equal s p u i (bin w) (low w) v

theorem middle {x y z w : Z} (hx : f x = f w) (hy : f y = f w)
    (hb : bin z = bin w) (hl : low x ≤ low z) (hu : low z ≤ low y) :
    f z = f w := by
  rw [equal_iff] at hx hy ⊢
  refine ⟨hb,le_antisymm ?_ ?_⟩
  · exact (move _ _ _ hu).1.trans_eq hy.2
  exact hx.2.symm.trans_le (move _ _ _ hl).1

theorem increment {x y : Z} (h : low x < low y) :
    bin (x+1) = bin x ∧ low (x+1) ≤ low y ∧ low x ≤ low (x+1) := by
  change (low x).val < (low y).val at h
  simp only [bin,low,Fin.ext_iff,Fin.le_def,Fin.val_add,Fin.val_one] at *
  omega

/-- Each fiber ends at just one word in the cyclic order. -/
theorem endpoint {x y : Z} (h : f x = f y)
    (hx : f (x+1) ≠ f x) (hy : f (y+1) ≠ f y) : x = y := by
  rcases lt_trichotomy (low x) (low y) with h'|h'|h'
  · obtain ⟨hb,hu,hl⟩ := increment h'
    exact (hx (middle s p u i rfl h.symm hb hl hu)).elim
  · have hb := ((equal_iff s p u i x y).mp h).1
    exact parts.injective (Prod.ext hb h')
  obtain ⟨hb,hu,hl⟩ := increment h'
  exact (hy (middle s p u i rfl h hb hl hu)).elim
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
