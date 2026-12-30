module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsAdd
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeGoldCarry

@[expose] public section
/-! The lowered ADD computes the carry by comparing the wrapped
sum with its first operand. The 32-bit SBB result is zero-extended
before the final wrapping addition. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def sbb (carry : Bool) :=
  ((0 + wordModulus - carry.toNat) % wordModulus) &&& epsilon

theorem sbb_eq (b : Bool) : sbb b = if b then epsilon else 0 := by
  cases b <;> rfl

def carryAdd (x y : ℕ) :=
  let s := (x+y) % wordModulus
  (s + sbb (decide (s < x))) % wordModulus

def plain : VM := machine fun _ _ => none

theorem asm_word (x y : ℕ) :
    Code.evaluate plain Code.goldAsm 2 [.word x,.word y] = some (.word (carryAdd x y)) := by
  rfl

theorem carry_eq (x y : ℕ) (hx : x < wordModulus) (hy : y < wordModulus)
    (sum : x+y < wordModulus + goldilocksModulus) :
    carryAdd x y = (x+y) % wordModulus + if wordModulus ≤ x+y then epsilon else 0 := by
  simp only [carryAdd,sbb_eq,decide_eq_true_eq]
  unfold wordModulus epsilon goldilocksModulus at *
  split_ifs <;> omega

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
