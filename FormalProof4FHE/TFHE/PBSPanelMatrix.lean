module
public import FormalProof4FHE.TFHE.PBSStairMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble

abbrev Col := Fin 27
abbrev Step := Nibble.Stage

/-- Thirteen pairs of columns and the remaining group 26. A row
collects its own column and the preceding pair. The final row collects
all except the last pair. -/
def takeAt (j k : Col) : Bool :=
  decide (k = j ∨ (if j.val = 26 then k.val < 24 else k.val / 2 + 1 = j.val / 2))

def weight (j : Col) : Z :=
  if j.val = 26 then 1 else (-2)^(12-j.val/2)

def chosen (i : Step) : Col := ⟨24 - 8*i.val,by omega⟩

def entry (i : Step) (k : Col) : Z :=
  if k.val = 26 then (((16^i.val - 1)/3 : ℕ) : Z)
  else if k = chosen i then 1
  else if (chosen i).val/2 < k.val/2 then -(-2)^(k.val/2 - 1 - (chosen i).val/2)
  else 0

theorem unique : Function.Injective chosen := by
  intro i j h
  have hh := congrArg Fin.val h
  simp only [chosen,Fin.val_mk] at hh
  apply Fin.ext
  omega

set_option maxHeartbeats 800000 in
theorem total (k : Col) : (∑ j, if takeAt j k then weight j else 0) = 1 := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem amount (i : Step) : (∑ k, entry i k) = 16^i.val := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 2400000 in
theorem inverse (i : Step) (j : Col) :
    (∑ k, if takeAt j k then entry i k else 0) = if chosen i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
