module
public import FormalProof4FHE.TFHE.PBSSliceCellCoordinate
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
  (b : Bin) (r : Low)

theorem periodic {x y c : ℤ} (h : x ≡ y [ZMOD 65536]) :
    ((-nearest (x-c) 5:ℤ) : Fin 2048) = ((-nearest (y-c) 5:ℤ) : Fin 2048) := by
  apply Fin.ext
  rw [Fin.val_intCast, Fin.val_intCast]
  unfold Int.ModEq at h
  norm_num [nearest,halfStep]
  omega

def read (w : Z) := Seam.frame s p (replace u i w)

theorem first :
    (read s p u i (word b r)).1 = cell (base s p u i b) (rest u i) (s.key i) r := by
  simp only [read,Seam.frame,Scalar.sample,cell,index,correction]
  exact periodic (body s p u i b r)

theorem second :
    (read s p u i (word b r)).2 = Function.update (Seam.bins u) i b := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    change bin (replace u i (word b r) i) = b
    simp only [replace,Function.update_self,(unpack b r).1]
  rw [Function.update_of_ne h]
  simp only [read,Seam.frame,Seam.bins,replace,Function.update_of_ne h]

theorem equal (w : Z) :
    read s p u i w = read s p u i (word b r) ↔
    bin w = b ∧ level (base s p u i b) (rest u i) (s.key i) (low w) =
      level (base s p u i b) (rest u i) (s.key i) r := by
  have h : (read s p u i w).2 i = bin w := by
    change bin (replace u i w i) = bin w
    simp [replace]
  have h₁ : read s p u i w = read s p u i (word b r) → bin w = b := by
    intro he
    rw [←h,he,second,Function.update_self]
  by_cases hb : bin w = b
  · have he : w = word b (low w) := by rw [←hb,restore]
    rw [he,Prod.ext_iff,first,first,second,second,same,(unpack ..).1,(unpack ..).2]
    simp
  exact iff_of_false (mt h₁ hb) fun h => hb h.1
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
