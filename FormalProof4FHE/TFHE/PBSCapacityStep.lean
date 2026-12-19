module
public import FormalProof4FHE.TFHE.PBSBranchCone
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

/- Information supplied by an exact switch-table shift at one query. -/
open Classical in
def value (q : Record) : ℕ :=
  if Free q then 16 else if Stride.Shiftable q then 14 else 0

def gain : List Cipher → ℕ
  | [] => 0
  | c::cs => value ⟨cs,c⟩ + gain cs

def point (x : Fin 16384) : Z := ⟨x.val,by omega⟩

theorem point_inj : Function.Injective (fun x => point x * (4:Z)) := by
  intro x y h
  have he := congrArg Fin.val h
  change x.val * 4 % 65536 = y.val * 4 % 65536 at he
  omega

theorem multiple (q : Record) :
    ∃ (e : Direction) (v : Fin (2^value q) → Z),
      (∀ x ∈ q.prior, coeff x e = 0) ∧ Function.Injective (fun i => v i * coeff q.current e) := by
  classical
  by_cases h : Free q
  · rw [show value q = 16 by simp [value,h]]
    obtain ⟨e,he,hh⟩ := h
    refine ⟨e,id,he,?_⟩
    rw [hh]
    exact fun _ _ he => by simpa using he
  by_cases ht : Stride.Shiftable q
  · rw [show value q = 14 by simp [value,h,ht]]
    obtain ⟨e,he,hh⟩ := ht
    refine ⟨e,point,he,?_⟩
    rw [hh]
    exact point_inj
  rw [show value q = 0 by simp [value,h,ht]]
  exact ⟨0,fun _ => 0,fun _ _ => by simp [coeff],fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩

theorem shift_le (q : Record) (h : Stride.Shiftable q) : 14 ≤ value q := by
  rw [value]
  split
  · decide
  decide

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
