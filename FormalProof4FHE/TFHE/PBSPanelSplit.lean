module
public import FormalProof4FHE.TFHE.PBSPanelPool
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble

def twice (y : Cipher) := Native.combine .nand y y

variable (s : Setup stock) (b : Bool) (e : Word)
variable (y : Cipher) (g : Suffix → Col) (j : Col)

def portion : RightMask :=
  (0,fun i => if takeAt j (g i) then (y (some (rear i))).toFin else 0)

theorem clipped (i : Suffix) :
    encrypt s (rightMask (portion y g j)) b e (some (rear i)) =
      if takeAt j (g i) then y (some (rear i)) else 0 := by
  rw [encrypt_rear]
  by_cases h : takeAt j (g i)
  · simp only [rightMask,portion,ite_eq_left h]
    exact toInt_word _
  simp only [rightMask,portion,ite_eq_right h]
  rfl

theorem digits (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r (twice (encrypt s (rightMask (portion y g j)) b e)) =
      if takeAt j (g i) then Direct.digit i r (twice y) else 0 := by
  simp only [Direct.digit,twice,Native.combine,clipped]
  split
  · rfl
  exact signedDigit_zero stock.ksBits stock.ksRows (by decide) r

theorem split_rows (bits : Col → Bool) (errors : Col → Word) :
    grouped (twice y)
      (fun a => twice (encrypt s (rightMask (portion y g a)) (bits a) (errors a))) g :=
  fun l i r => digits s (bits l) (errors l) y g l i r

theorem active_first :
    active (Stair.request s b e (Stair.row 0)) := by
  refine ⟨pivot,Stair.bottom,?_⟩
  rw [Stair.response_digit]
  decide

theorem alone_first :
    alone (Stair.request s b e (Stair.row 0)) := by
  intro i hi r
  have hh : i.val ≠ 0 := fun he => hi (Fin.ext he)
  rw [Stair.response_digit]
  simp [Stair.row,hh,Stair.value]
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
