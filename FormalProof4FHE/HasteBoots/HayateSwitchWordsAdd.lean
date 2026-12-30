module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeGoldOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.NativeGoldArithmetic

@[expose] public section
/-! Two overflowing operations and the conditional correction in
Goldilocks reduction. The argument range is the full native word. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

abbrev V := Cell Unit
abbrev VM := Machine Unit Unit
abbrev Fn := ℕ → List V → Option V

def globals : Bank Unit
  | 127 => .word epsilon
  | 134 => .word goldilocksModulus
  | _ => .empty

def machine (call : Fn) : VM := ⟨globals,fun id xs m => (call id xs).map (·,m)⟩

def overflow : Fn
  | 446,[.word x,.word y] =>
    some (.pair (.word ((x + y) % wordModulus)) (.flag (decide (wordModulus ≤ x + y))))
  | 405,[.word x,.word y] =>
    some (.pair (.word ((x + wordModulus - y) % wordModulus)) (.flag (decide (x < y))))
  | _,_ => none

def args (x y : ℕ) : List V := [.word x,.word y,.absent]

def correction (b : Bool) := b.toNat * epsilon % wordModulus

theorem correction_eq (b : Bool) : correction b = if b then epsilon else 0 := by
  cases b <;> rfl

def total (x y : GoldWord) := addLow x y + correction (decide (wordModulus ≤ x.val + y.val))

def addResult (x y : GoldWord) :=
  if wordModulus ≤ total x y then (total x y % wordModulus + epsilon) % wordModulus
  else total x y % wordModulus

theorem add_word (x y : GoldWord) :
    Code.evaluate (machine overflow) Code.wordAdd 5 (args x.val y.val) =
      some (.word (addResult x y)) := by
  let vm := machine overflow
  let m := Code.before vm Code.wordAdd 2 (args x.val y.val) ()
  have step : Code.invoke vm Code.wordAdd 3 (args x.val y.val) () =
      .atBlock (if decide (wordModulus ≤ total x y) then 5 else 6) m := by rfl
  have ret : Code.invoke vm Code.wordAdd 5 (args x.val y.val) () =
      .returned (.word (addResult x y)) () := by
    rw [show 5 = 3+2 from rfl,Code.invoke_add,step]
    unfold addResult
    by_cases h : wordModulus ≤ total x y <;> simp only [h,decide_true,decide_false,
      Bool.false_eq_true,ite_true,ite_false] <;> rfl
  unfold Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl

theorem add_eq (x y : GoldWord) : addResult x y = (add x y).val := by
  have h : total x y = addLow x y + addCorrection x y := by
    simp [total,correction_eq,addCorrection]
  have lt := (add_bounds x y).1
  change _ = addRaw x y
  simp only [addResult,addRaw,← h] at lt ⊢
  split
  · next le =>
      rw [ite_eq_left le] at lt
      exact Nat.mod_eq_of_lt lt
  · simp

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
