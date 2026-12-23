module
public import FormalProof4FHE.TFHE.PBSLayerProbe
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ}
abbrev Duo (n : ℕ) := Fin n × Fin n
variable (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word)

def leaf (a : Fin n) (m : MasksIn n) := encrypt s (rightMask (m a)) (bits a) (e a)

def first (p : Duo n) (m : MasksIn n) :=
  Native.combine .nand (leaf s bits e p.1 m) (leaf s bits e p.2 m)

def mixed (b : Fin n) (x : Cipher) (m : MasksIn n) :=
  Native.combine .nand (leaf s bits e b m) x

theorem entry_leaf (a : Fin n) (m : MasksIn n) (i : Suffix) :
    rearWord (leaf s bits e a m) i ≡ ((m a).2 i).val [ZMOD 2^32] := by
  rw [rearWord,leaf,encrypt_rear]
  norm_num [Int.ModEq,rightMask]

theorem entry_nand (x y : Cipher) (i : Suffix) :
    rearWord (Native.combine .nand x y) i ≡
    -(rearWord x i) - rearWord y i [ZMOD 2^32] := by
  have h := combine_eq .nand x y (some (rear i))
  simpa [rearWord,Gate.form,sub_eq_add_neg] using h

def Shift (f : MasksIn n → Cipher) (a : Fin n) (d : ℕ) (l : ℤ) :=
  ∀ (m : MasksIn n) (u : Code) (j : Fin 80),
    rearWord (f (m+shiftIn a d u)) (pos80 j) ≡
    rearWord (f m) (pos80 j) + l*(u j).val [ZMOD 2^32]

theorem shift_leaf (a b : Fin n) (d : ℕ) :
    Shift (leaf s bits e b) a d (if b = a then d else 0) := by
  intro m u j
  refine (entry_leaf _ _ _ _ _ _).trans (Int.ModEq.trans ?_
    ((entry_leaf _ _ _ _ _ _).add_right _).symm)
  have hi : (⟨(pos80 j).val%80,by omega⟩ : Fin 80) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  by_cases h : b = a
  · simp only [shiftIn,Pi.add_apply,Prod.snd_add,h,ite_true,Fin.val_add,hi]
    norm_num [Int.ModEq]
  simp [shiftIn,h]

theorem moves_nand (f g : MasksIn n → Cipher) (a : Fin n) (d : ℕ) (x y k : ℤ)
    (hf : Shift f a d x) (hg : Shift g a d y) (he : x + y = 262144*k) :
    Moves (fun m => probe (Native.combine .nand (f m) (g m))) a d k := by
  intro m u j
  rw [← Int.cast_natCast (R := ZMod 2) (u j).val,← Int.cast_mul]
  apply probe_delta
  refine (entry_nand _ _ _).trans (((hf m u j).neg.sub (hg m u j)).trans ?_)
  refine Int.ModEq.trans ?_ ((entry_nand _ _ _).sub_right _).symm
  apply congrArg (fun z : ℤ => z % 2^32)
  linear_combination -((u j).val:ℤ)*he

def base (p : Duo n) (m : MasksIn n) := probe (first s bits e p m)

theorem moves_base (p : Duo n) (a : Fin n) (d : ℕ) (k : ℤ)
    (he : (if p.1 = a then (d:ℤ) else 0) + (if p.2 = a then (d:ℤ) else 0) = 262144*k) :
    Moves (base s bits e p) a d k :=
  moves_nand _ _ _ _ _ _ _ (shift_leaf s bits e a p.1 d) (shift_leaf s bits e a p.2 d) he

theorem shift_const (x : Cipher) (a : Fin n) (d : ℕ) :
    Shift (fun _ => x) a d 0 := by
  intro m u j
  simp

theorem moves_mixed (a b : Fin n) (x : Cipher) (d : ℕ) (k : ℤ)
    (he : (if b = a then (d:ℤ) else 0) = 262144*k) :
    Moves (fun m => probe (mixed s bits e b x m)) a d k :=
  moves_nand _ _ _ _ _ _ _ (shift_leaf s bits e a b d) (shift_const x a d) (by simpa using he)

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
