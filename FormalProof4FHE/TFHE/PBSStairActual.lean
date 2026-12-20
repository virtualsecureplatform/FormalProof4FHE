module
public import FormalProof4FHE.TFHE.PBSStairProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
variable (t : Twiddles) (bits : Fin 14 → Bool) (x : Hybrid.Base 13)
variable (V : SwitchMasks)
local notation "f" => Hybrid.input bits x
local notation "bk" => Pinned.actual t bits (program 13) x V
local notation "z" => Hybrid.query (Book.regs bk) (op 13)

theorem current_eq (hx : x.2.1 = masks) (j : ℕ) (hj : j < 14) :
    current f j = request (secret x.1.1) (Shared.Circuit.source bits j)
      (x.2.2 ⟨j,hj⟩) (pattern j) := by
  have hh : Fin.ofNat 14 j = (⟨j,hj⟩ : Fin 14) := Fin.ext (Nat.mod_eq_of_lt hj)
  simp only [current,Hybrid.input,Circuit.inputs,hx]
  change Native.combine .nand
    (encrypt _ (rightMask (masks (Fin.ofNat 14 j))) _ (x.2.2 (Fin.ofNat 14 j)))
    (encrypt _ (rightMask (masks (Fin.ofNat 14 j))) _ (x.2.2 (Fin.ofNat 14 j))) = _
  rw [hh]
  rfl

theorem history (hx : x.2.1 = masks) : realizes (bk).log 13 := by
  intro i hi d
  have hp : pattern i.val = row i.val := ite_eq_left hi
  rw [Pinned.actual,log_entry _ _ _ _ _ _ _ hi,current_eq bits x hx _ (by omega),hp]
  exact row_coeff _ _ _ d i

theorem last (hx : x.2.1 = masks) : finalRow z 13 := by
  intro d
  rw [Pinned.actual,newest,current_eq bits x hx _ (by decide),show pattern 13 = total 13 by rfl]
  exact total_coeff _ _ _ d _

def separates : Prop :=
  Pinned.passes (program 13) (op 13) siteAt bk ∧
  ∀ d, Nibble.silent (bk).log 13 d → coeff z d = 0

theorem occurs (hx : x.2.1 = masks) : separates t bits x V := by
  obtain ⟨h₁,h₂⟩ := separate (history t bits x V hx) (last t bits x V hx)
  refine ⟨⟨?_,?_,?_⟩,h₂⟩
  · rw [Pinned.enabled,length]
    exact h₁
  · rw [Pinned.earlier,length]
    exact fun he => False.elim (by change 13+13 < 13 at he;omega)
  rw [Pinned.earlier,length]
  exact fun he => False.elim (by change 13+13 < 13 at he;omega)
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
