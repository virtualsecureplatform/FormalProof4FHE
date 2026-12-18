module

public import FormalProof4FHE.TFHE.PBSFFTBackend

@[expose] public section

/-!
# Bit-level identities for TFHEpp's conventional 32 → 16 → 32 path

The C++ decomposition numbers digits from the most significant field.
The mathematical rotation and switching proofs use the opposite order.
The 16-bit mask addition in BRModSwitch is promoted to a wider integer,
whereas the corrected body is narrowed before shifting.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native

abbrev High := BitVec 32
abbrev LowWord := BitVec 16

theorem unsigned (w : ℕ) (x : ℤ) : ((BitVec.ofInt w x).toNat:ℤ) = x % 2^w := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  rfl

theorem signed (x : ℤ) : (BitVec.ofInt 32 x).toInt = Fourier.signed x := by
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofInt]
  unfold Fourier.signed
  split <;> omega

theorem decrypt (x : High) : decide (0 < x.toInt) = decodeWord ⟨x.toNat,x.isLt⟩ := by
  have hx := x.isLt
  rw [BitVec.toInt_eq_toNat_cond,decodeWord,decide_eq_decide]
  dsimp only
  split <;> omega

section Decomposition

variable {w l : ℕ}

def fieldShift (w : ℕ) (i : Fin l) : ℕ := 32 - (i.val+1)*w

theorem fieldShift_eq (h : l*w ≤ 32) (i : Fin l) :
    fieldShift w i = (32-l*w) + i.rev.val*w := by
  have hm : (i.val+1)*w ≤ l*w := Nat.mul_le_mul_right w i.isLt
  rw [fieldShift, Fin.val_rev, Nat.sub_mul]
  omega

theorem gadget_eq (h : l*w ≤ 32) (i : Fin l) :
    (2:ℤ)^fieldShift w i = gadget w l i.rev := by
  rw [fieldShift_eq h, pow_add, Nat.mul_comm i.rev.val, pow_mul, gadget]

theorem offset_eq (w l : ℕ) :
    offset w l = ∑ i : Fin l, ((2:ℤ)^w)^i.val * halfStep w := by
  induction l with
  | zero => simp [offset]
  | succ l ih =>
    simp only [offset,ih,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,
      pow_succ',mul_assoc,Finset.mul_sum]

def wordOffset (w l : ℕ) : ℤ :=
  ∑ i : Fin l, (2:ℤ)^fieldShift w i * halfStep w

theorem wordOffset_eq (h : l*w ≤ 32) :
    wordOffset w l = (2:ℤ)^(32-l*w) * offset w l := by
  rw [wordOffset,offset_eq,Finset.mul_sum]
  simp_rw [gadget_eq h,gadget,mul_assoc]
  exact Equiv.sum_comp (Fin.revPerm (n := l))
    (fun i => (2:ℤ)^(32-l*w) * (((2:ℤ)^w)^i.val * halfStep w))

def mask (w : ℕ) : High := (1#32 <<< w) - 1

theorem mask_eq (hw : w < 32) : (mask w).toNat = 2^w - 1 := by
  have h : (2:ℕ)^w < 2^32 := pow_lt_pow_right₀ (by decide) hw
  have hp := Nat.two_pow_pos w
  simp only [mask,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    BitVec.ofNat_eq_ofNat,Nat.shiftLeft_eq]
  omega

def shifted (w l : ℕ) (x : High) : High :=
  x + BitVec.ofInt 32 (wordOffset w l) + BitVec.ofNat 32 (halfStep (32-l*w))

theorem shifted_eq (x : ℤ) (h : l*w ≤ 32) :
    ((shifted w l (BitVec.ofInt 32 x)).toNat:ℤ) =
    (x + 2^(32-l*w)*offset w l + halfStep (32-l*w)) % 2^32 := by
  rw [shifted,wordOffset_eq h, ← BitVec.ofInt_add]
  have he (n : ℕ) : BitVec.ofNat 32 n = BitVec.ofInt 32 n := by simp
  rw [he, ← BitVec.ofInt_add,unsigned]

def getDigit (w : ℕ) (x : High) (i : Fin l) : ℤ :=
  let a := shifted w l x
  (((a >>> fieldShift w i) &&& mask w).toNat:ℤ) - halfStep w

/-- Both the nonzero switching slot and the multiplier of a CMUX row
are selected by this unsigned shift and mask. -/
theorem getDigit_eq (x : ℤ) (hw : w < 32) (h : l*w ≤ 32) (i : Fin l) :
    getDigit w (BitVec.ofInt 32 x) i = signedDigit w l x i.rev := by
  simp only [getDigit,BitVec.toNat_and,mask_eq hw,BitVec.toNat_ushiftRight,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow,Nat.cast_ofNat,shifted_eq x h,
    gadget_eq h,signedDigit,digit,gadget]
  rw [Int.ediv_ediv_of_nonneg (by positivity)]

end Decomposition

/-- tfhe/keyswitch.hpp adds the half-step on the unsigned high torus. -/
def narrow (x : High) : LowWord := ((x + 32768#32) >>> 16).setWidth 16

theorem narrow_eq (x : ℤ) : narrow (BitVec.ofInt 32 x) = BitVec.ofInt 16 (nearest x 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [narrow,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    BitVec.toNat_ofInt,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,nearest,halfStep]
  omega

/-- The carry is retained in moded[i]. At the last half-step this gives
the identity shift 2048 and is distinct from the skip value zero. -/
def maskIndex (x : LowWord) : LowWord := ((x.setWidth 32 + 16#32) >>> 5).setWidth 16

def residual (x : LowWord) : ℤ := (x - (maskIndex x <<< 5)).toInt

theorem maskIndex_eq (x : LowWord) : ((maskIndex x).toNat:ℤ) = nearest x.toNat 5 := by
  have h := x.isLt
  simp only [maskIndex,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,nearest,halfStep]
  omega

theorem residual_eq (x : LowWord) : residual x = roundingError x.toNat 5 := by
  have hx := x.isLt
  have hm := maskIndex_eq x
  simp only [residual,BitVec.toInt_eq_toNat_cond,BitVec.toNat_sub,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,roundingError,nearest,halfStep] at *
  split <;> omega

def correction {n : ℕ} (x : Fin n → LowWord) : ℤ := ∑ i, residual (x i)

theorem correction_le {n : ℕ} (x : Fin n → LowWord) (hn : n ≤ 1024) :
    |correction x| ≤ 16384 := by
  have h (i : Fin n) : |residual (x i)| ≤ 16 := by
    rw [residual_eq, abs_le, roundingError, halfStep]
    omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  simp
  omega

def bodyIndex (x : LowWord) (c : ℤ) : LowWord :=
  2048#16 - (BitVec.ofInt 16 ((x.toNat:ℤ) - c.tdiv 2 + 16) >>> 5)

theorem bodyIndex_eq (x : LowWord) (c : ℤ) :
    ((bodyIndex x c).toNat:ℤ) = 2048 - nearest (x.toNat - c.tdiv 2) 5 % 2048 := by
  simp only [bodyIndex,BitVec.toNat_sub,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    BitVec.toNat_ofInt,Nat.shiftRight_eq_div_pow,nearest,halfStep]
  omega

theorem bodyIndex_mod (x : LowWord) (c : ℤ) :
    ((bodyIndex x c).toNat:ℤ) ≡ -nearest (x.toNat - c.tdiv 2) 5 [ZMOD 2048] := by
  rw [bodyIndex_eq,Int.ModEq]
  omega

theorem body_fits (x : LowWord) {c : ℤ} (hc : |c| ≤ 16384) :
    -(2^63) ≤ (x.toNat:ℤ) - c.tdiv 2 + 16 ∧ (x.toNat:ℤ) - c.tdiv 2 + 16 < 2^63 := by
  have hx := x.isLt
  have he := Int.tmod_add_tdiv_mul c 2
  rw [abs_le] at hc
  rcases Int.tmod_two_eq c with h|h|h <;> omega

end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native
