module
public import FormalProof4FHE.TFHE.PBSCoincideExtract
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
def single (x y : Cipher) := ∃ d, coeff x d = 1 ∧ coeff y d = 0
def either (x y : Cipher) := single x y ∨ single y x
def opposite (x y : Cipher) := ∃ d, coeff x d = 1 ∧ coeff y d = -1

abbrev Slot := Fin 2
def atSlot (v : ℤ) (j : Slot) (w : Z) :=
  -(digitSign v : Z) * (if slot v = j.val then w else 0)

def select (x y : ℤ) :=
  ∃ j : Slot, ∃ w : Z, atSlot x j w = 1 ∧ atSlot y j w = 0

theorem choice (x y : ℤ) (hx : -2 ≤ x ∧ x < 2) (hy : -2 ≤ y ∧ y < 2) :
    select x y ∨ select y x ∨ x = y ∨
    (x % 2 = y % 2 ∧ ∃ j : Slot, ∃ w : Z, atSlot x j w = 1 ∧ atSlot y j w = -1) := by
  obtain ⟨_,_⟩ := hx
  obtain ⟨_,_⟩ := hy
  interval_cases x <;> interval_cases y
  all_goals first
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inl ⟨0,1,by decide,by decide⟩
    | exact Or.inl ⟨0,-1,by decide,by decide⟩
    | exact Or.inl ⟨1,1,by decide,by decide⟩
    | exact Or.inr (Or.inl ⟨0,1,by decide,by decide⟩)
    | exact Or.inr (Or.inl ⟨0,-1,by decide,by decide⟩)
    | exact Or.inr (Or.inl ⟨1,1,by decide,by decide⟩)
    | exact Or.inr (Or.inr (Or.inr ⟨by decide,0,1,by decide,by decide⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by decide,0,-1,by decide,by decide⟩))

variable (x y : Cipher) (i : Suffix) (r : Fin stock.ksRows)

theorem signal (h : select (Direct.digit i r x) (Direct.digit i r y)) : single x y := by
  obtain ⟨j,w,hj,hw⟩ := h
  exact ⟨singleRow i r j w,(single_eq _ _ _ _ _).trans hj,(single_eq _ _ _ _ _).trans hw⟩

theorem local_case (he : ¬either x y) :
    Direct.digit i r x % 2 = Direct.digit i r y % 2 ∧
      (Direct.digit i r x = Direct.digit i r y ∨ opposite x y) := by
  rcases choice _ _ (Five.digit_range i r x) (Five.digit_range i r y) with
      h|h|h|⟨hp,j,w,hx,hy⟩
  · exact False.elim (he (Or.inl (signal _ _ i r h)))
  · exact False.elim (he (Or.inr (signal _ _ i r h)))
  · exact ⟨by rw [h],Or.inl h⟩
  exact ⟨hp,Or.inr ⟨singleRow i r j w,(single_eq _ _ _ _ _).trans hx,
    (single_eq _ _ _ _ _).trans hy⟩⟩
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
