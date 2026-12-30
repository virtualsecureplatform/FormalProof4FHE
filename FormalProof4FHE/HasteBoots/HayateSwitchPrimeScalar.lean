module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeMultiply
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeScalar

@[expose] public section
/-! The scalar dispatch uses the same canonical inputs. Check its
two branch tests and the wrapping instructions on each outgoing edge. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

open NativeGoldArithmetic (WideWord low highHigh highLow mulWide)
open NativeGoldSolinas (raw low2 product reduceRaw)

namespace Scalar

def op : Action
  | 762,[.word x,.word y] => some (.word (sub64 x y))
  | 763,[.word x,.word y] => some (.word (add64 x y))
  | _,_ => none

def vm : VM := plain op

def item (x : Word) : V := .word x.val
def args (x y : Word) : List V := [.empty,item x,item y]
def plus (x y : Word) := Code.evaluate vm Code.singlePlus 2 (args x y)
def minus (x y : Word) := Code.evaluate vm Code.singleMinus 2 (args x y)

theorem plus_eq (x y : Word) : plus x y = some (item (NativeGoldSolinas.add x y)) := by
  let p := Code.singlePlus
  let m := Code.before vm p 0 (args x y) ()
  have h : Code.invoke vm p 1 (args x y) () =
      Progress.atBlock (if decide (x.val ≥ sub64 goldilocksModulus y.val) then 1 else 2) m := rfl
  rw [neg_eq] at h
  rw [plus,Code.evaluate,Code.eval,show 2 = 1+1 from rfl,Code.invoke_add,h]
  have a := x.isLt
  have b := y.isLt
  have : goldilocksModulus < 2^64 := by decide
  by_cases e : goldilocksModulus - y.val ≤ x.val
  · rw [decide_eq_true e,ite_eq_left rfl]
    change some (Cell.word (sub64 x.val (sub64 goldilocksModulus y.val))) =
      some (Cell.word (NativeGoldSolinas.addRaw x y))
    rw [neg_eq,sub64,NativeGoldSolinas.addRaw,ite_eq_left e]
    congr 2
    omega
  · rw [decide_eq_false e,ite_eq_right (by decide)]
    change some (Cell.word (add64 x.val y.val)) = some (Cell.word (NativeGoldSolinas.addRaw x y))
    rw [add64,NativeGoldSolinas.addRaw,ite_eq_right e,Nat.mod_eq_of_lt (by omega)]

theorem minus_eq (x y : Word) : minus x y = some (item (NativeGoldSolinas.sub x y)) := by
  let p := Code.singleMinus
  let m := Code.before vm p 0 (args x y) ()
  have h : Code.invoke vm p 1 (args x y) () =
      Progress.atBlock (if decide (x.val ≥ y.val) then 1 else 2) m := rfl
  rw [minus,Code.evaluate,Code.eval,show 2 = 1+1 from rfl,Code.invoke_add,h]
  have a := x.isLt
  have b := y.isLt
  have : goldilocksModulus < 2^64 := by decide
  by_cases e : y.val ≤ x.val
  · rw [decide_eq_true e,ite_eq_left rfl]
    change some (Cell.word (sub64 x.val y.val)) = some (Cell.word (NativeGoldSolinas.subRaw x y))
    rw [sub64,NativeGoldSolinas.subRaw,ite_eq_left e]
    congr 2
    omega
  · rw [decide_eq_false e,ite_eq_right (by decide)]
    change some (Cell.word (add64 x.val (sub64 goldilocksModulus y.val))) =
      some (Cell.word (NativeGoldSolinas.subRaw x y))
    rw [neg_eq,add64,NativeGoldSolinas.subRaw,ite_eq_right e,Nat.mod_eq_of_lt (by omega)]

end Scalar

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
