module
public import FormalProof4FHE.TFHE.PBSFiveCases
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant
abbrev ChoicesIn := Fin 128 → Fin 2
def offsetIn (u : ChoicesIn) : MasksIn 1 := fun _ =>
  (0,fun i => ⟨131072*(u ⟨i.val%128,by omega⟩).val,by omega⟩)

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
theorem parity_offsetIn (m : MasksIn 1) (u : ChoicesIn) (j : Fin 128) :
    let i : Suffix := ⟨j.val,by change _ < 394;omega⟩
    parity (firstQuery k bits e (m + offsetIn u)) i =
      (parity (firstQuery k bits e m) i + (u j).val) % 2 := by
  intro i
  have hi : (⟨i.val%128,by omega⟩ : Fin 128) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hv : ((m + offsetIn u) 0).2 i = (m 0).2 i + (offsetIn u 0).2 i := rfl
  have he := entry k bits e (m + offsetIn u) i
  have hf := entry k bits e m i
  have hu : ((offsetIn u 0).2 i).val = 131072 * (u j).val := by simp only [offsetIn,hi]
  rw [hv,Fin.val_add,hu] at he
  unfold parity
  rw [low_eq,low_eq]
  push_cast at he
  exact change_parity _ _ _ (u j).val _ hf he


theorem cancel_mod : ∀ a b c : Oct, a ≠ 0 → a * b = a * c → modTwo b = modTwo c := by
  decide +kernel

theorem via5_bound (y z w x : Cipher) (a : Factors) :
    (𝔼 m, flag (via (firstQuery k bits e m) y z w x a)) ≤ 1/2^128 := by
  apply perm_bound _ (fun u => Equiv.addRight (offsetIn u))
  intro m
  refine (unique_bound _ ?_).trans ?_
  · intro u v hu hv
    funext j
    apply Fin.ext
    let i : Suffix := ⟨j.val,by change _ < 394;omega⟩
    let l := axis i 1
    have hh := cancel_mod a.1 _ _ hu.1
      (add_right_cancel (add_right_cancel (add_right_cancel ((hu.2 l).symm.trans (hv.2 l)))))
    rw [to_bit,to_bit] at hh
    have he := congrArg (fun a : ZMod 2 => (a.val:ℤ)) hh
    change ((bitRow (firstQuery k bits e (m + offsetIn u)) (lowSlot i ⟨0,by decide⟩)).val:ℤ) =
      ((bitRow (firstQuery k bits e (m + offsetIn v)) (lowSlot i ⟨0,by decide⟩)).val:ℤ) at he
    rw [slot_bit,slot_bit] at he
    change parity (firstQuery k bits e (m + offsetIn u)) i =
      parity (firstQuery k bits e (m + offsetIn v)) i at he
    have h := (parity_offsetIn k bits e m u j).symm.trans (he.trans (parity_offsetIn k bits e m v j))
    have := (v j).isLt
    have := (u j).isLt
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  norm_num


end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
