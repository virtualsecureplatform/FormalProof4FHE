module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsCarry

@[expose] public section
/-! Word splitting, masking, multiplication and the optional borrow
correction before the assembly shim. Check its precondition explicitly
on every call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def top (w : WideWord) := (w.val >>> (64 % 128)) % wordModulus
def upper (w : WideWord) := top w >>> (32 % 64)
def product (w : WideWord) := ((top w &&& epsilon) * epsilon) % wordModulus
def diff (w : WideWord) := (low w + wordModulus - upper w) % wordModulus
def corrected (w : WideWord) :=
  if low w < upper w then (diff w + wordModulus - epsilon) % wordModulus else diff w

theorem top_eq (w : WideWord) : top w = w.val / wordModulus := by
  rw [top,Nat.shiftRight_eq_div_pow]
  change (w.val / wordModulus) % wordModulus = _
  apply Nat.mod_eq_of_lt
  have := w.isLt
  unfold wordModulus
  omega

theorem upper_eq (w : WideWord) : upper w = highHigh w := by
  rw [upper,top_eq,Nat.shiftRight_eq_div_pow]
  rfl

theorem product_bound (w : WideWord) : highLow w * epsilon < wordModulus := by
  unfold highLow radix epsilon wordModulus
  omega

theorem product_eq (w : WideWord) : product w = highLow w * epsilon := by
  rw [product,top_eq,show (w.val / wordModulus &&& epsilon) = highLow w from
    Nat.and_two_pow_sub_one_eq_mod _ 32,Nat.mod_eq_of_lt (product_bound w)]

theorem corrected_eq (w : WideWord) : corrected w = reduceLow w := by
  have loan := (reduce_bounds w).1
  simp only [corrected,diff,upper_eq,reduceLow]
  unfold wordModulus epsilon at *
  split_ifs <;> omega

def shim (x y : ℕ) : Option V :=
  if x < wordModulus ∧ y < wordModulus ∧ x+y < wordModulus + goldilocksModulus then
    Code.evaluate plain Code.goldAsm 2 [.word x,.word y]
  else none

theorem shim_eq (w : WideWord) :
    shim (corrected w) (product w) = some (.word (reduce w).val) := by
  have hx : reduceLow w < wordModulus := by
    unfold reduceLow wordModulus
    omega
  have hy := product_bound w
  have lt := (reduce_bounds w).2.1
  rw [corrected_eq,product_eq,shim,ite_eq_left ⟨hx,hy,lt⟩,asm_word,carry_eq _ _ hx hy lt]
  rfl

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
