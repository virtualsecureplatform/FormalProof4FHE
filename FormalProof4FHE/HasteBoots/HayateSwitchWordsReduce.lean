module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsSplit

@[expose] public section
/-! The two paths of reduce128 converge before the checked shim call.
The proof gives the native output even when it is a lazy representative. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open NativeFieldRepresentation NativeFields NativeGoldArithmetic

namespace Words

def reduceCall : Fn
  | 509,[.wide w] => Code.evaluate plain Code.goldSplit 1 [.wide w]
  | 510,[.word x,.word y] => shim x y
  | id,xs => overflow id xs

def vm := machine reduceCall

def finishMem (m : Locals Unit Unit) : Locals Unit Unit :=
  match Code.goldReduce.blocks.find? (fun b => b.number == 6) with
  | some b => {m with slots := Bank.update globals m.slots b.body}
  | none => m

theorem finish (w : WideWord) (m : Locals Unit Unit)
    (left : m.slots 10 = .word (corrected w))
    (right : m.slots 8 = .word (top w &&& epsilon)) :
    vm.run Code.goldReduce (.atBlock 6 m) 2 = .returned (.word (reduce w).val) () := by
  change vm.run Code.goldReduce (Code.resume 0 8
    ((reduceCall 510 [m.slots 10,.binary .wrapMul (m.slots 8) (.word epsilon)]).map
      (·,finishMem m))) 1 = _
  rw [left,right]
  change vm.run Code.goldReduce (Code.resume 0 8
    ((shim (corrected w) (product w)).map (·,finishMem m))) 1 = _
  rw [shim_eq]
  rfl

def reduceRun (n : ℕ) := Code.evaluate vm Code.goldReduce 6 [.wide n]

theorem reduce_eq (w : WideWord) : reduceRun w.val = some (.word (reduce w).val) := by
  let m := Code.before vm Code.goldReduce 2 [.wide w.val] ()
  have step : Code.invoke vm Code.goldReduce 3 [.wide w.val] () =
      .atBlock (if decide (low w < upper w) then 5 else 6) m := by rfl
  have ret : Code.invoke vm Code.goldReduce 6 [.wide w.val] () =
      .returned (.word (reduce w).val) () := by
    rw [show 6 = 3 + 3 from rfl,Code.invoke_add,step]
    by_cases h : low w < upper w
    · simp only [h,decide_true,ite_true]
      change vm.run Code.goldReduce (vm.run Code.goldReduce (.atBlock 5 m) 1) 2 = _
      apply finish w
      · rw [corrected,ite_eq_left h]; rfl
      · rfl
    · simp only [h,decide_false,Bool.false_eq_true,ite_false]
      have e := finish w m (by rw [corrected,ite_eq_right h]; rfl) rfl
      rw [show 3 = 2+1 from rfl,Machine.run_add,e]
      rfl
  unfold reduceRun Code.evaluate
  rw [Code.eval_iff.mpr ret]
  rfl

end Words
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
