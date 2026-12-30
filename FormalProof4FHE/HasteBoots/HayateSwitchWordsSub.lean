module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsAdd

@[expose] public section
/-! Run sub_reduce on the complete lazy input range. The second
correction can only execute after a second borrow. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def adjust (x y : GoldWord) := correction (decide (x.val < y.val))

def subResult (x y : GoldWord) :=
  let z := (subLow x y + wordModulus - adjust x y) % wordModulus
  if subLow x y < adjust x y then (z + wordModulus - epsilon) % wordModulus else z

theorem sub_word (x y : GoldWord) :
    Code.evaluate (machine overflow) Code.wordSub 5 (args x.val y.val) =
      some (.word (subResult x y)) := by
  let vm := machine overflow
  let m := Code.before vm Code.wordSub 2 (args x.val y.val) ()
  have step : Code.invoke vm Code.wordSub 3 (args x.val y.val) () =
      .atBlock (if decide (subLow x y < adjust x y) then 5 else 6) m := by rfl
  have ret : Code.invoke vm Code.wordSub 5 (args x.val y.val) () =
      .returned (.word (subResult x y)) () := by
    rw [show 5 = 3+2 from rfl,Code.invoke_add,step]
    unfold subResult
    by_cases h : subLow x y < adjust x y <;> simp only [h,decide_true,decide_false,
      Bool.false_eq_true,ite_true,ite_false] <;> rfl
  unfold Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl

theorem sub_eq (x y : GoldWord) : subResult x y = (sub x y).val := by
  have h : adjust x y = subCorrection x y := by simp [adjust,correction_eq,subCorrection]
  have xl := x.isLt
  have yl := y.isLt
  change _ = subRaw x y
  simp only [subResult,subRaw,h,subLow,subCorrection,epsilon,wordModulus] at *
  split_ifs <;> omega

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
