module
public import FormalProof4FHE.TFHE.PBSHistoryRadius
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

def low (c : Cipher) (i : Suffix) := Direct.digit i ⟨0,by decide⟩ c
def parity (c : Cipher) (i : Suffix) := low c i % 2
def axis (i : Suffix) (u : Z) := singleRow i ⟨0,by decide⟩ ⟨0,by decide⟩ u

theorem low_eq (c : Cipher) (i : Suffix) :
    low c i = ((((c (some (rear i))).toNat:ℤ) + 262144 * Tail.offset 2 7 + 131072)
      % 4294967296 / 262144) % 4 - 2 := by
  simp only [low,Direct.digit,ksDigit,signedDigit,Tail.digit,
    show stock.ksBits = 2 by rfl,show stock.ksRows = 7 by rfl, pow_zero,Int.ediv_one]
  rfl

theorem axis_val (c : Cipher) (i : Suffix) :
    coeff c (axis i (-(digitSign (low c i) : Z))) =
      if parity c i = 0 then 0 else 1 := by
  rw [axis,single_eq]
  change -(digitSign (low c i) : Z) *
    (if slot (low c i) = 0 then -(digitSign (low c i) : Z) else 0) = _
  have h : low c i = -2 ∨ low c i = -1 ∨ low c i = 0 ∨ low c i = 1 := by
    rw [low_eq]; omega
  unfold parity
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

theorem even_axis (c : Cipher) (i : Suffix) (h : parity c i = 0) (u : Z) :
    coeff c (axis i u) = 0 := by
  rw [axis,single_eq]
  change -(digitSign (low c i) : Z) * (if slot (low c i) = 0 then u else 0) = 0
  have h' : low c i = -2 ∨ low c i = 0 := by
    unfold parity at h
    rw [low_eq] at h ⊢
    omega
  rcases h' with h'|h' <;> norm_num [h',slot,digitSign]

theorem matching (x y : Cipher) (ha : active y) (hf : ¬ Free ⟨[x,x],y⟩) :
    parity x = parity y := by
  funext i
  by_cases hx : parity x i = 0
  · by_cases hy : parity y i = 0
    · exact hx.trans hy.symm
    apply False.elim
    apply hf
    refine ⟨axis i (-(digitSign (low y i) : Z)),?_,(axis_val y i).trans (ite_eq_right hy)⟩
    simp [even_axis x i hx]
  by_cases hy : parity y i = 0
  · obtain ⟨d,_,hd⟩ := available y ha
    change coeff y d = 1 at hd
    let e := axis i (-(digitSign (low x i) : Z))
    have he : coeff x e = 1 := (axis_val x i).trans (ite_eq_right hx)
    have hz : coeff y e = 0 := even_axis y i hy _
    apply False.elim
    apply hf
    refine ⟨History.adjust d e (-coeff x d),?_,?_⟩
    · simp [linear,he]
    · change coeff y _ = 1
      rw [linear,hz,hd,mul_zero,add_zero]
  unfold parity at *
  omega

abbrev Shifts := Fin 80 → Fin 2
def move (u : Shifts) : MasksIn 1 := fun _ =>
  (0,fun i => ⟨131072*(u ⟨i.val%80,by omega⟩).val,by omega⟩)

variable (k : Secret) (bits : Fin 1 → Bool) (e : Fin 1 → Word)
def firstQuery (m : MasksIn 1) :=
  let x := inputs bits k (m,e) 0
  Native.combine .nand x x

theorem entry (m : MasksIn 1) (i : Suffix) :
    ((firstQuery k bits e m (some (rear i))).toNat:ℤ) ≡
      -2 * ((m 0).2 i).val [ZMOD 2^32] := by
  let x := inputs bits k (m,e) 0
  have he := combine_eq .nand x x (some (rear i))
  have hx : x (some (rear i)) = BitVec.ofInt 32 ((m 0).2 i).val :=
    encrypt_rear (Shared.Circuit.source bits 0) (secret k) (rightMask (m 0)) (e 0) i
  rw [hx] at he
  change ((Native.combine .nand x x (some (rear i))).toNat:ℤ) ≡ _ [ZMOD 2^32]
  norm_num [Gate.form,Native.unsigned,Int.ModEq] at he ⊢
  omega

theorem change_parity (x y a b z : ℤ)
    (h : x ≡ -2 * a [ZMOD 2^32]) (g : y ≡ -2 * ((a+131072*b)%4294967296) [ZMOD 2^32]) :
    ((y + z + 131072) % 4294967296 / 262144 % 4 - 2) % 2 =
    (((x + z + 131072) % 4294967296 / 262144 % 4 - 2) % 2 + b) % 2 := by
  norm_num [Int.ModEq] at h g
  omega

theorem parity_move (m : MasksIn 1) (u : Shifts) (j : Fin 80) :
    let i : Suffix := ⟨j.val,by change _ < 394;omega⟩
    parity (firstQuery k bits e (m + move u)) i =
      (parity (firstQuery k bits e m) i + (u j).val) % 2 := by
  intro i
  have hi : (⟨i.val%80,by omega⟩ : Fin 80) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hv : ((m + move u) 0).2 i = (m 0).2 i + (move u 0).2 i := rfl
  have he := entry k bits e (m + move u) i
  have hf := entry k bits e m i
  have hu : ((move u 0).2 i).val = 131072 * (u j).val := by simp only [move,hi]
  rw [hv,Fin.val_add,hu] at he
  unfold parity
  rw [low_eq,low_eq]
  push_cast at he
  exact change_parity _ _ _ (u j).val _ hf he

theorem parity_bound (c : Cipher) :
    (𝔼 m, flag (parity (firstQuery k bits e m) = parity c)) ≤ 1/2^80 := by
  apply perm_bound _ (fun u => Equiv.addRight (move u))
  intro m
  apply unique_average
  · intro u v hu hv
    funext j
    apply Fin.ext
    let i : Suffix := ⟨j.val,by change _ < 394;omega⟩
    have hh := congrFun (hu.trans hv.symm) i
    have h₁ := parity_move k bits e m u j
    have h₂ := parity_move k bits e m v j
    change parity (firstQuery k bits e (m + move u)) i =
      parity (firstQuery k bits e (m + move v)) i at hh
    have he := h₁.symm.trans (hh.trans h₂)
    clear h₁ h₂ hh
    by_contra hn
    have hv' := (v j).isLt
    have hu' := (u j).isLt
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
