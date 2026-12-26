module
public import FormalProof4FHE.TFHE.PBSFiveExtension
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

/-- Look at one magnitude-one slot in the lowest decomposition level.
The value is the parity of the low signed digit. -/
def probe (x : Cipher) (i : Suffix) := bitRow x (axis i 1)

def rearWord (x : Cipher) (i : Suffix) : ℤ := (x (some (rear i))).toNat

theorem probe_val (x : Cipher) (i : Suffix) :
    ((probe x i).val:ℤ) = parity x i := slot_bit _ _ ⟨0,by decide⟩

theorem shift_digit (x y z b : ℤ) (h : y ≡ x - 262144*b [ZMOD 2^32]) :
    ((y + z + 131072) % 4294967296 / 262144 % 4 - 2) % 2 =
    (((x + z + 131072) % 4294967296 / 262144 % 4 - 2) % 2 + b) % 2 := by
  norm_num [Int.ModEq] at h
  omega

theorem probe_delta (x y : Cipher) (i : Suffix) (b : ℤ)
    (h : rearWord y i ≡ rearWord x i - 262144*b [ZMOD 2^32]) :
    probe y i = probe x i + b := by
  apply ZMod.val_injective
  apply Nat.cast_injective (R := ℤ)
  rw [probe_val,ZMod.val_add,Int.natCast_emod,Int.natCast_add,probe_val,ZMod.val_intCast]
  unfold parity
  rw [low_eq,low_eq]
  unfold rearWord at h
  rw [shift_digit _ _ (262144 * Tail.offset 2 7) b h]
  norm_num

theorem probe_inactive (x : Cipher) (h : ¬ active x) : probe x = 0 := by
  funext i
  have hz : low x i = 0 := not_ne_iff.mp fun he => h ⟨i,⟨0,by decide⟩,he⟩
  apply ZMod.val_injective
  apply Nat.cast_injective (R := ℤ)
  rw [probe_val,parity,hz,Pi.zero_apply,ZMod.val_zero]
  rfl

theorem probe_match (x y : Cipher) (h : parity x = parity y) : probe x = probe y := by
  funext i
  apply ZMod.val_injective
  apply Nat.cast_injective (R := ℤ)
  rw [probe_val,probe_val,h]

variable {n : ℕ}
abbrev Code := Fin 80 → Fin 2
def pos80 (j : Fin 80) : Suffix := ⟨j.val,by change _ < 394; omega⟩

def shiftIn (a : Fin n) (d : ℕ) (u : Code) : MasksIn n :=
  fun b => (0,if b = a then (fun i =>
    ⟨d * (u ⟨i.val % 80,by omega⟩).val % 4294967296, by omega⟩) else 0)

def Moves (f : MasksIn n → Suffix → ZMod 2) (a : Fin n) (d : ℕ) (b : ZMod 2) :=
  ∀ (m : MasksIn n) (u : Code) (j : Fin 80),
    f (m + shiftIn a d u) (pos80 j) = f m (pos80 j) + b * (u j).val

def mobile (f : MasksIn n → Suffix → ZMod 2) := ∃ a d, Moves f a d 1

theorem mobile_bound (f : MasksIn n → Suffix → ZMod 2) (h : mobile f)
    (p : Suffix → ZMod 2) : (𝔼 m, flag (f m = p)) ≤ 1/2^80 := by
  obtain ⟨a,d,h⟩ := h
  apply perm_bound _ (fun u => Equiv.addRight (shiftIn a d u))
  intro m
  refine (Five.unique_bound _ ?_).trans ?_
  · intro u v hu hv
    funext j
    apply Fin.ext
    have he := (h m u j).symm.trans ((congrFun (hu.trans hv.symm) (pos80 j)).trans (h m v j))
    have hf := congrArg ZMod.val (add_left_cancel he)
    rw [one_mul,one_mul,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (u j).isLt,
      Nat.mod_eq_of_lt (v j).isLt] at hf
    exact hf
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  norm_num

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
