module
public import FormalProof4FHE.HasteBoots.HayateKeyCodewords

@[expose] public section
/-!
# Scalar transform for public-key codewords

The reference check first subtracts the low half from the high
half at increasing strides. It pads those Boolean coefficients
with zeroes and uses decreasing butterfly sizes. This file proves
the decimation-in-frequency step and its bit-reversed point order.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyTransform

open ConcreteNTTBitReverse (word word_lt word_involutive)
open WhirBooleanRows (join encode)
open WhirCosetEvaluation (value reverse_bit)
open Finset
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

theorem high {b i : ℕ} (width : b+1 ≤ 64) (lt : i < 2^b) (a : Bool) :
    word (b+1) (a.toNat * 2^b + i) = 2*word b i + a.toNat := by
  have h := reverse_bit width (word_lt b i (by omega)) a
  rw [word_involutive b i (by omega) lt] at h
  rw [← h,word_involutive _ _ width]
  have := word_lt b i (by omega)
  rw [pow_succ]
  cases a <;> simp <;> omega

variable {F : Type} [Field F]

def low (d : ℕ) (a : ℕ → F) (i : ℕ) := a i + a (2^d+i)
def highPart (d : ℕ) (w : F) (a : ℕ → F) (i : ℕ) := (a i - a (2^d+i)) * w^i

def dif : ℕ → F → (ℕ → F) → ℕ → F
  | 0, _, a => a
  | d+1, w, a =>
    join d (dif d (w^2) (low d a)) (dif d (w^2) (highPart d w a))

def evaluation (d : ℕ) (a : ℕ → F) (x : F) := ∑ i ∈ range (2^d), x^i * a i

theorem halves (d : ℕ) (a : ℕ → F) (x : F) :
    evaluation (d+1) a x =
      evaluation d (fun i => a i + x^(2^d : ℕ) * a (2^d+i)) x := by
  rw [evaluation,pow_succ,Nat.mul_two,sum_range_add,evaluation,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem even (d : ℕ) (w : F) (a : ℕ → F) (e : ℕ) (h : w^(2^d : ℕ) = -1) :
    evaluation d (low d a) ((w^2)^e) = evaluation (d+1) a (w^(2*e)) := by
  have eq : (w^(2*e))^(2^d : ℕ) = 1 := by
    rw [← pow_mul,Nat.mul_comm (2*e),pow_mul,h,pow_mul]
    simp
  rw [halves,eq,pow_mul]
  simp only [one_mul]
  rfl

theorem odd (d : ℕ) (w : F) (a : ℕ → F) (e : ℕ) (h : w^(2^d : ℕ) = -1) :
    evaluation d (highPart d w a) ((w^2)^e) = evaluation (d+1) a (w^(2*e+1)) := by
  have eq : (w^(2*e+1))^(2^d : ℕ) = -1 := by
    rw [← pow_mul,Nat.mul_comm (2*e+1),pow_mul,h,pow_succ,pow_mul]
    simp
  rw [halves,eq,pow_succ w (2*e),pow_mul w 2 e,evaluation,evaluation]
  apply sum_congr rfl
  intro i _
  rw [highPart,mul_pow]
  ring

theorem transform (d : ℕ) (w : F) (a : ℕ → F) (i : ℕ)
    (width : d ≤ 64) (lt : i < 2^d) (half : 0 < d → w^(2^(d-1) : ℕ) = -1) :
    dif d w a i = evaluation d a (w ^ word d i) := by
  induction d generalizing w a i with
  | zero =>
    have hi : i = 0 := by simp at lt; exact lt
    simp [hi,dif,evaluation]
  | succ d ih =>
    have h : w^(2^d : ℕ) = -1 := half (by omega)
    have step (pos : 0 < d) : (w^2)^(2^(d-1) : ℕ) = -1 := by
      rw [← pow_mul,← pow_succ',Nat.sub_add_cancel pos,h]
    rw [dif]
    by_cases lo : i < 2^d
    · have rev := high width lo false
      simp only [Bool.toNat_false,zero_mul,zero_add,add_zero] at rev
      rw [WhirBooleanRows.left lo,ih _ _ _ (by omega) lo step,rev,even _ _ _ _ h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lo)
    rw [pow_succ] at lt
    have hj : j < 2^d := by omega
    have rev := high width hj true
    simp only [Bool.toNat_true,one_mul] at rev
    rw [WhirBooleanRows.right,ih _ _ _ (by omega) hj step,rev,odd _ _ _ _ h]

end
end FormalProof4FHE.HasteBoots.HayateKeyTransform
